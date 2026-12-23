module

public import QXY.Codes
public import QXY.Power
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Amplifying a prescribed set of directed hops in the presence of a real flux. -/

@[expose] public section
noncomputable section

open Classical Matrix Finset NormedSpace

namespace QXY

variable {m n : ℕ} {c J β : ℝ} {f : Arc n → ℝ}

structure SmallFlux (f : Arc n → ℝ) : Prop where
  anti : ∀ a, f (rev a) = -f a
  bound : ∀ a, |f a| ≤ (side n : ℝ)⁻¹

theorem inv_side (n : ℕ) : (side n : ℝ)⁻¹ ≤ 1/4 := by
  rw [← one_div]
  exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast (show 4 ≤ side n by unfold side; omega))

theorem SmallFlux.exp_le (hf : SmallFlux f) (a : Arc n) : Real.exp (f a) ≤ 4/3 := by
  have h := (le_abs_self _).trans ((hf.bound a).trans (inv_side n))
  exact (Real.exp_le_exp.mpr h).trans
    ((Real.exp_le_two_add_div_two_sub (by norm_num : (0:ℝ) ≤ 1/4) (by norm_num)).trans
      (by norm_num))

def boost (v : List (Arc n)) (a : Arc n) : ℝ := if a ∈ v then 16 else 1

def amplified (c : ℝ) (f : Arc n → ℝ) (v : List (Arc n)) (a : Arc n) :=
  c * Real.exp (f a) * boost v a

def evenWeight (w : Arc n → ℝ) (a : Arc n) := (w a + w (rev a)) / 2

theorem symm_gen (m : ℕ) (w : Arc n → ℝ) :
    symmPart (gen m n w) = gen m n (evenWeight w) := by
  rw [symmPart, gen_transpose, gen_scale, gen_scale, ← gen_add]
  apply congrArg (gen m n)
  funext a
  unfold evenWeight
  ring

theorem even_rev (w : Arc n → ℝ) (a : Arc n) : evenWeight w (rev a) = evenWeight w a := by
  rw [evenWeight, evenWeight, rev_rev, add_comm]

theorem boost_ge (v : List (Arc n)) (a : Arc n) : 1 ≤ boost v a := by
  unfold boost
  split <;> norm_num

theorem amplified_nn (hc : 0 ≤ c) (f : Arc n → ℝ) (v : List (Arc n)) (a : Arc n) :
    0 ≤ amplified c f v a :=
  mul_nonneg (mul_nonneg hc (Real.exp_pos _).le) (zero_le_one.trans (boost_ge v a))

theorem amplified_ge (hc : 0 ≤ c) (hf : SmallFlux f) (v : List (Arc n)) (a : Arc n) :
    c ≤ evenWeight (amplified c f v) a := by
  have h (b : Arc n) : c * Real.exp (f b) ≤ amplified c f v b :=
    le_mul_of_one_le_right (mul_nonneg hc (Real.exp_pos _).le) (boost_ge _ _)
  have e : c * Real.cosh (f a) = (c * Real.exp (f a) + c * Real.exp (f (rev a))) / 2 := by
    rw [hf.anti, Real.cosh_eq]; ring
  refine (le_mul_of_one_le_right hc (Real.one_le_cosh (f a))).trans ?_
  rw [e, evenWeight]
  exact div_le_div_of_nonneg_right (add_le_add (h _) (h _)) (by norm_num)

theorem amplified_extra (hc : 0 ≤ c) (hf : SmallFlux f) (v : List (Arc n)) (a : Arc n) :
    amplified c f v a ≤ c * Real.exp (f a) + (if a ∈ v then 20*c else 0) := by
  unfold amplified boost
  split
  · nlinarith [mul_le_mul_of_nonneg_left (hf.exp_le a) hc]
  · simp

theorem flux_cost (hc : 0 ≤ c) (hf : SmallFlux f) :
    ∑ a, (c * Real.exp (f a) - c) ≤ 4*c := by
  have h : ∑ a, (c * Real.exp (f a) - c) = ∑ a, c * (Real.cosh (f a) - 1) := by
    let g (a : Arc n) := c * Real.exp (f a) - c
    have e : ∑ a, c * (Real.cosh (f a) - 1) = ∑ a, (g a + g (rev a)) / 2 := by
      refine sum_congr rfl fun a _ => ?_
      unfold g
      rw [hf.anti, Real.cosh_eq]
      ring
    rw [e, ← Finset.sum_div, sum_add_distrib, sum_rev]
    change ∑ a, g a = _
    ring
  rw [h]
  have ht (a : Arc n) : c * (Real.cosh (f a) - 1) ≤ c * ((side n : ℝ)⁻¹)^2 := by
    have he := hf.bound a
    refine mul_le_mul_of_nonneg_left ?_ hc
    refine (cosh_loss (he.trans ((inv_side n).trans (by norm_num)))).trans ?_
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) he 2
  refine (sum_le_sum (fun a _ => ht a)).trans_eq ?_
  rw [sum_const, card_univ, Fintype.card_prod, card_bond, Fintype.card_bool, nsmul_eq_mul]
  push_cast
  have hp := side_pos n
  field_simp
  ring

theorem total_cost (hc : 0 ≤ c) (hf : SmallFlux f) (v : List (Arc n)) :
    ∑ a, (evenWeight (amplified c f v) a - c) ≤ 4*c + v.length*(20*c) := by
  let w := amplified c f v
  have h : ∑ a, (evenWeight w a - c) = ∑ a, (w a - c) := by
    unfold evenWeight
    rw [sum_sub_distrib, ← Finset.sum_div, sum_add_distrib, sum_rev, sum_sub_distrib]
    ring
  rw [h]
  have he (a : Arc n) : w a - c ≤ c * Real.exp (f a) - c + if a ∈ v.toFinset then 20*c else 0 := by
    simp only [List.mem_toFinset]
    rw [sub_add_eq_add_sub]
    exact sub_le_sub (amplified_extra hc hf v a) le_rfl
  refine (sum_le_sum (fun a _ => he a)).trans ?_
  rw [sum_add_distrib, ← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul]
  exact add_le_add (flux_cost hc hf)
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr v.toFinset_card_le) (by positivity))

end QXY
