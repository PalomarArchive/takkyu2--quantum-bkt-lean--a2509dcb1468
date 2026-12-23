module

public import QXY.Settings
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! An explicit (very conservative) finite choice of the spin. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Ray

theorem log_linear (a x : ℝ) (ha' : 1 ≤ a) (hx : 0 < x) (h : a ≤ x) :
    Real.log x ≤ (Real.log a + 1) / a * x := by
  have ha : 0 < a := by linarith
  have hr := Real.log_le_sub_one_of_pos (div_pos hx ha)
  rw [Real.log_div hx.ne' ha.ne'] at hr
  rw [div_mul_eq_mul_div, le_div_iff₀ ha]
  have hl := Real.log_nonneg ha'
  linarith [(le_div_iff₀ ha).mp (show Real.log x - Real.log a + 1 ≤ x/a by linarith),
    mul_le_mul_of_nonneg_left h hl]

theorem dyadic_cover : Covered ((2:ℝ)^4327)⁻¹ (2^4340) := by
  refine ⟨by positivity,fun k hk => ?_⟩
  have h : (2:ℝ)^4340 < (k:ℝ) := by exact_mod_cast hk
  have hx : 0 < (k:ℝ) := lt_trans (by positivity) h
  have hg := log_linear _ _ (one_le_pow₀ (by norm_num)) hx h.le
  have hh : (Real.log ((2:ℝ)^4340)+1) / 2^4340 ≤ (2^4327 : ℝ)⁻¹ := by
    rw [Real.log_pow,div_le_iff₀ (by positivity),
      show ((2:ℝ)^4327)⁻¹ * 2^4340 = 2^13 by
        rw [show 4340 = 4327+13 from rfl,pow_add,inv_mul_cancel_left₀ (by positivity)]]
    push_cast
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  rw [← Real.exp_log (pow_pos hx k),← Real.exp_neg,penalty,Real.exp_le_exp,Real.log_pow]
  rw [neg_mul,neg_le_neg_iff,sq,← mul_assoc,mul_comm _ (Real.log k)]
  exact mul_le_mul_of_nonneg_right (hg.trans (mul_le_mul_of_nonneg_right hh hx.le)) hx.le

set_option exponentiation.threshold 7000 in
theorem tail_dyadic : Real.exp (24*2^1087 - ((2^1093:ℕ):ℝ)/2) < tiny := by
  rw [← neg_sub, Real.exp_neg]
  apply inv_lt_of_inv_lt₀ tiny_pos
  refine lt_of_lt_of_le ?_ (Real.add_one_le_exp _)
  norm_num [tiny,rare]

set_option exponentiation.threshold 7000 in
def concrete : Settings where
  t := 2^1087
  K := 2^1093
  ξ := (2^2141)⁻¹
  ε := (2^4327)⁻¹
  T := 2^4340
  positive := by positivity
  broad := by norm_num [softness,rare]
  tail := tail_dyadic
  xi := by positivity
  xi_le := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  cost := by norm_num [tiny,rare]
  weak := by norm_num [softness,rare]
  low := by norm_num
  covered := dyadic_cover
  order := Nat.pow_le_pow_right (by decide) (by decide)

set_option exponentiation.threshold 7000 in
theorem concrete_large {m : ℕ} (hm : 2^6492 ≤ spin m) : Large concrete m := by
  have hs : 2^6492 ≤ cap m :=
    hm.trans (by unfold cap; exact le_add_of_nonneg_right (by norm_num))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hs (show 0 ≤ ((2:ℝ)^2141)⁻¹ by positivity))
  change 1024 * (((2^4340:ℕ):ℝ)+1) ≤ ((2:ℝ)^2141)⁻¹ * 2^6492
  rw [show 6492 = 2141+4351 from rfl,pow_add,inv_mul_cancel_left₀ (by positivity)]
  norm_num

end QXY.Ray
