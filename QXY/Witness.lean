module

public import QXY.MarkCost
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Summing over a finite family of possible directed witnesses. -/

@[expose] public section
noncomputable section

open Classical Finset Matrix NormedSpace

namespace QXY

variable {m n k : ℕ} {c J β r C Y : ℝ} {I : Type} [Fintype I]

theorem counting (hJ : 0 ≤ J) (hβ : 0 ≤ β) (h : β * J * cap m ^ 2 ≤ 1/32)
    {B : Op m n} (hb : Bound B r) (hr : 0 ≤ r) (hC : 0 ≤ C)
    (v : I → List (Arc n)) (hv : ∀ i, (v i).length = k)
    (f : I → Arc n → ℝ) (hf : ∀ i, SmallFlux (f i))
    {g : List (Arc n) → ℝ} (hsum : HasSum (fun l => level l g) Y)
    (hw : ∀ u, 0 < g u → ∃ i, (v i).Nodup ∧ v i ⊆ u ∧
      g u ≤ C * (bare (β*J) B u * Real.exp (fieldSum (f i) u))) :
    Y ≤ Fintype.card I * (2 * C * r * Z m n J β) * (1/8 : ℝ)^k := by
  let w (i : I) := amplified (β*J) (f i) (v i)
  have hc := mul_nonneg hβ hJ
  have hn (u : List (Arc n)) (i : I) : 0 ≤ wt (w i) B u :=
    wt_nn (amplified_nn hc (f i) (v i)) hb.1 u
  have hu (u : List (Arc n)) : 16^k * g u ≤ ∑ i, C * wt (w i) B u := by
    by_cases he : 0 < g u
    · obtain ⟨i,h₁,h₂,h₃⟩ := hw u he
      have he' := marked_word hc hb.1 (f i) h₁ h₂
      rw [hv] at he'
      refine (mul_le_mul_of_nonneg_left h₃ (by positivity : (0 : ℝ) ≤ 16 ^ k)).trans ?_
      rw [mul_left_comm]
      exact (mul_le_mul_of_nonneg_left he' hC).trans
        (single_le_sum (f := fun j => C * wt (w j) B u)
          (fun j _ => mul_nonneg hC (hn u j)) (mem_univ i))
    · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) (not_lt.mp he)).trans
        (sum_nonneg fun j _ => mul_nonneg hC (hn u j))
  have he : (16 : ℝ)^k * Y ≤ ∑ i, C * (exp (gen m n (w i)) * B).trace := by
    refine hasSum_le ?_ (hsum.mul_left _) (hasSum_sum (s := univ)
      fun i _ => (level_sum (w i) B).mul_left C)
    intro l
    simp only [level, Finset.mul_sum]
    rw [sum_comm (s := (univ : Finset I))]
    exact sum_le_sum fun _ _ => hu _
  have ht (i : I) : C * (exp (gen m n (w i)) * B).trace ≤
      C * (r * (2 * 2^k * Z m n J β)) := by
    have hh := mark_trace hJ hβ (hf i) (v i) hb hr h
    rw [hv] at hh
    exact mul_le_mul_of_nonneg_left hh hC
  have w' := he.trans (sum_le_sum (s := univ) fun i _ => ht i)
  rw [sum_const, card_univ, nsmul_eq_mul] at w'
  apply le_of_mul_le_mul_left _ (by positivity : (0 : ℝ) < 16^k)
  refine w'.trans_eq ?_
  rw [mul_comm ((16:ℝ)^k), mul_assoc _ ((1/8 : ℝ)^k), ← mul_pow,
    show (1/8 : ℝ) * 16 = 2 by norm_num]
  ring

theorem flux_zero (n : ℕ) : SmallFlux (fun _ : Arc n => 0) :=
  ⟨fun _ => (neg_zero).symm, fun _ => by rw [abs_zero]; exact inv_nonneg.mpr (Nat.cast_nonneg _)⟩

def uniformFlux (i b : Bool) (a : Arc n) : ℝ :=
  (if b then -(drift i a : ℝ) else (drift i a : ℝ)) / side n

theorem drift_rev (i : Bool) (a : Arc n) : drift i (rev a) = -drift i a := by
  rcases a with ⟨e,b⟩
  cases b <;> simp [drift, rev] <;> split <;> simp

theorem uniform_small (n : ℕ) (i b : Bool) : SmallFlux (n := n) (uniformFlux i b) := by
  constructor
  · intro a
    cases b <;> simp [uniformFlux, drift_rev, neg_div]
  intro a
  have h : |(drift i a : ℝ)| ≤ 1 := by exact_mod_cast drift_bound i a
  have he : |(drift i a : ℝ) / side n| ≤ (side n : ℝ)⁻¹ := by
    rw [abs_div, abs_of_nonneg (side_pos n).le, ← one_div]
    exact div_le_div_of_nonneg_right h (Nat.cast_nonneg _)
  cases b <;> simpa [uniformFlux, neg_div] using he

theorem field_uniform (i b : Bool) (u : List (Arc n)) :
    fieldSum (uniformFlux i b) u =
      (if b then -(displacement i u : ℝ) else (displacement i u : ℝ)) / side n := by
  induction u with
  | nil => cases b <;> simp [fieldSum, displacement]
  | cons a u ih =>
    change uniformFlux i b a + fieldSum (uniformFlux i b) u = _
    rw [ih, show displacement i (a::u) = drift i a + displacement i u from rfl]
    cases b <;> simp [uniformFlux, add_div, neg_div]
    ring

theorem field_select (i : Bool) (u : List (Arc n)) (h : Balanced u) :
    ∃ b, fieldSum (uniformFlux i b) u = |(wind i u : ℝ)| := by
  have hp := side_pos n
  have he : (displacement i u : ℝ) / side n = wind i u := by
    rw [displacement_eq, h, zero_add, Int.cast_mul, Int.cast_natCast]
    field_simp
  by_cases h' : 0 ≤ (wind i u : ℝ)
  · exact ⟨false, by rw [field_uniform, abs_of_nonneg h']; exact he⟩
  exact ⟨true, by rw [field_uniform, abs_of_neg (not_le.mp h'), ite_eq_left rfl, neg_div, he]⟩

theorem sq_exp (x : ℝ) : x^2 ≤ 4 * Real.exp |x| := by
  have h : |x| / 2 ≤ Real.exp (|x| / 2) := by linarith [Real.add_one_le_exp (|x| / 2)]
  have k := pow_le_pow_left₀ (by positivity) h 2
  rw [sq (Real.exp _), ← Real.exp_add, add_halves] at k
  nlinarith [sq_abs x]

end QXY
