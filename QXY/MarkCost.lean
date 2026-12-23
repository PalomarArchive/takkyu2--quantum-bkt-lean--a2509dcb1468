module

public import QXY.Marked
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Cost of the amplification and the injection of a prescribed directed subword. -/

@[expose] public section
noncomputable section

open Classical Matrix NormedSpace Finset

namespace QXY

variable {m n : ℕ} {c J β r : ℝ} {f : Arc n → ℝ}

theorem price (hc : 0 ≤ c) (hf : SmallFlux f) (v : List (Arc n))
    (h : c * cap m ^ 2 ≤ 1/32) :
    Real.exp ((∑ a, (evenWeight (amplified c f v) a - c)) * cap m ^ 2) ≤ 2 * 2 ^ v.length := by
  have h₁ := mul_le_mul_of_nonneg_right (total_cost hc hf v) (sq_nonneg (cap m))
  have h₂ : (4*c + v.length*(20*c)) * cap m ^ 2 ≤ 5/8 + (v.length : ℝ)*(5/8) := by
    linarith [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg v.length)]
  have h₃ : Real.exp (5/8) ≤ 2 :=
    (Real.exp_le_two_add_div_two_sub (by norm_num : (0:ℝ) ≤ 5/8) (by norm_num)).trans (by norm_num)
  refine (Real.exp_le_exp.mpr (h₁.trans h₂)).trans ?_
  rw [Real.exp_add, Real.exp_nat_mul]
  exact mul_le_mul h₃ (pow_le_pow_left₀ (Real.exp_pos _).le h₃ _) (by positivity) (by norm_num)

theorem mark_trace (hJ : 0 ≤ J) (hβ : 0 ≤ β) (hf : SmallFlux f) (v : List (Arc n))
    {B : Op m n} (hb : Bound B r) (hr : 0 ≤ r) (h : β * J * cap m ^ 2 ≤ 1/32) :
    (exp (gen m n (amplified (β*J) f v)) * B).trace ≤
      r * ((2 * 2 ^ v.length) * Z m n J β) := by
  have e := insertion hb hr (gen m n (amplified (β*J) f v))
  rw [symm_gen] at e
  have hc := mul_nonneg hβ hJ
  refine e.trans (mul_le_mul_of_nonneg_left ?_ hr)
  refine (gen_cost m n J β (amplified_ge hc hf v) (even_rev _)).trans ?_
  exact mul_le_mul_of_nonneg_right (price hc hf v h) (Z_pos hJ hβ m n).le

theorem boost_factor_ge (v u : List (Arc n)) : 1 ≤ factor (boost v) u := by
  induction u with
  | nil => exact le_rfl
  | cons a u ih => exact one_le_mul_of_one_le_of_one_le (boost_ge v a) ih

theorem boost_on_self (v : List (Arc n)) : factor (boost v) v = 16 ^ v.length := by
  have he : v.map (boost v) = v.map (fun _ => (16 : ℝ)) :=
    List.map_eq_map_iff.mpr fun a ha => by rw [boost, ite_eq_left ha]
  rw [factor, he, List.map_const', List.prod_replicate]

theorem boost_factor {v u : List (Arc n)} (nd : v.Nodup) (h : v ⊆ u) :
    (16 : ℝ)^v.length ≤ factor (boost v) u := by
  obtain ⟨w,e⟩ := split_subword nd h
  rw [factor, (e.map _).prod_eq, List.map_append, List.prod_append]
  change _ ≤ factor (boost v) v * factor (boost v) w
  rw [boost_on_self]
  exact le_mul_of_one_le_right (by positivity) (boost_factor_ge v w)

def fieldSum (f : Arc n → ℝ) (u : List (Arc n)) := (u.map f).sum

theorem amplified_factor (c : ℝ) (f : Arc n → ℝ) (v u : List (Arc n)) :
    factor (amplified c f v) u =
    factor (fun _ => c) u * Real.exp (fieldSum f u) * factor (boost v) u := by
  induction u with
  | nil => simp [factor, fieldSum]
  | cons a u ih =>
    change amplified c f v a * factor (amplified c f v) u =
      c * factor (fun _ => c) u * Real.exp (f a + fieldSum f u) * (boost v a * factor (boost v) u)
    rw [ih, amplified, Real.exp_add]
    ring

theorem amplified_weight (c : ℝ) (f : Arc n → ℝ) (v u : List (Arc n)) (B : Op m n) :
    wt (amplified c f v) B u =
      bare c B u * Real.exp (fieldSum f u) * factor (boost v) u := by
  rw [bare, wt, wt, amplified_factor]
  ring

theorem marked_word (hc : 0 ≤ c) {B : Op m n} (hb : PositiveEntries B)
    (f : Arc n → ℝ) {v u : List (Arc n)} (nd : v.Nodup) (h : v ⊆ u) :
    (16 : ℝ)^v.length * (bare c B u * Real.exp (fieldSum f u)) ≤ wt (amplified c f v) B u := by
  rw [amplified_weight, mul_comm]
  exact mul_le_mul_of_nonneg_left (boost_factor nd h)
    (mul_nonneg (bare_nn hc hb u) (Real.exp_pos _).le)

end QXY
