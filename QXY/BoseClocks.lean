module

public import QXY.Filling
public import QXY.DyadicSpin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A completely explicit choice of clocks, independent of temperature, ceiling and volume. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Bose

open QXY.Ray

theorem dense_cover : Covered ((2:ℝ)^4423)⁻¹ (2^4436) := by
  refine ⟨by positivity,fun k hk => ?_⟩
  have h : (2:ℝ)^4436 < (k:ℝ) := by exact_mod_cast hk
  have hx : 0 < (k:ℝ) := lt_trans (by positivity) h
  have hg := log_linear _ _ (one_le_pow₀ (by norm_num)) hx h.le
  have hh : (Real.log ((2:ℝ)^4436)+1) / 2^4436 ≤ (2^4423 : ℝ)⁻¹ := by
    rw [Real.log_pow,div_le_iff₀ (by positivity),
      show ((2:ℝ)^4423)⁻¹ * 2^4436 = 2^13 by
        rw [show 4436 = 4423+13 from rfl,pow_add,inv_mul_cancel_left₀ (by positivity)]]
    push_cast
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  rw [← Real.exp_log (pow_pos hx k),← Real.exp_neg,penalty,Real.exp_le_exp,Real.log_pow]
  rw [neg_mul,neg_le_neg_iff,sq,← mul_assoc,mul_comm _ (Real.log k)]
  exact mul_le_mul_of_nonneg_right (hg.trans (mul_le_mul_of_nonneg_right hh hx.le)) hx.le

set_option exponentiation.threshold 7000 in
theorem dense_tail : Real.exp (100000000000*2^1087 - ((2^1125:ℕ):ℝ)/2) < tiny := by
  rw [← neg_sub, Real.exp_neg]
  apply inv_lt_of_inv_lt₀ tiny_pos
  refine lt_of_lt_of_le ?_ (Real.add_one_le_exp _)
  norm_num [tiny,rare]

set_option exponentiation.threshold 7000 in
def denseClocks : Settings where
  t := 2^1087
  K := 2^1125
  ξ := (2^2173)⁻¹
  ε := (2^4423)⁻¹
  T := 2^4436
  positive := by positivity
  broad := by norm_num [softness,rare]
  tail := by
    refine lt_of_le_of_lt (Real.exp_le_exp.mpr ?_) dense_tail
    exact sub_le_sub_right (mul_le_mul_of_nonneg_right (by norm_num) (by positivity)) _
  xi := by positivity
  xi_le := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  cost := by norm_num [tiny,rare]
  weak := by norm_num [softness,rare]
  low := by norm_num
  covered := dense_cover
  order := Nat.pow_le_pow_right (by decide) (by decide)


set_option exponentiation.threshold 7000 in
theorem dense_ample : Ample denseClocks :=
  ⟨by norm_num [denseClocks,tiny,rare],dense_tail⟩

end QXY.Bose
