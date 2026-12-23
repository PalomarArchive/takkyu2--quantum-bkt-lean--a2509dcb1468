module

public import QXY.PolarEnds
public import QXY.ShareRate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Pay out only nonnegative marked coefficients. Their fair mean equals the certified retained sum. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Polar

open QXY.Mark

variable {I : Type} {F : Mark.Field I} {S T : Finset I} {e t : I → ℝ}

def coupon (F : Mark.Field I) (A : Finset I) :=
  if Calibrated F then 2^A.card*(factor A.card*Zp (1/2) F.weight A) else 0

def faceValue (F : Mark.Field I) (S : Finset I) := fair S (coupon F)

theorem coupon_nn (F : Mark.Field I) (A : Finset I) : 0 ≤ coupon F A := by
  rw [coupon]
  split
  next h =>
    rcases le_or_gt A.card 122 with ha|ha
    · exact mul_nonneg (by positivity) (mul_nonneg (factor_bound _).1 (h.box.easy ha))
    rw [(factor_bound _).2 ha,zero_mul,mul_zero]
  exact le_rfl

theorem coupon_bound (F : Mark.Field I) (A : Finset I) : coupon F A ≤ (2:ℝ)^122 := by
  rw [coupon]
  split
  next h =>
    rcases le_or_gt A.card 122 with ha|ha
    · have ht := (FaceBound.cap h.box (by norm_num) (by norm_num) (S:=A)
        (by linarith [show (A.card:ℝ) ≤ 122 by exact_mod_cast ha])).2
      rw [Mark.Field.weight,prod_empty,mul_one] at ht
      refine (mul_le_of_le_one_right (by positivity) ?_).trans (pow_le_pow_right₀ (by norm_num) ha)
      exact (mul_le_of_le_one_left (h.box.easy ha) (factor_top _)).trans
        (ht.trans (pow_le_one₀ (by norm_num) (by norm_num)))
    rw [(factor_bound _).2 ha,zero_mul,mul_zero]
    positivity
  positivity

theorem coupon_term (h : Calibrated F) (ht : T ⊆ S) :
    (1/2:ℝ)^S.card * coupon F T =
      factor T.card * select (1/2) (Zp (1/2) F.weight) S T := by
  rw [coupon,ite_eq_left h,select,← mul_assoc,
    show S.card = S.card-T.card+T.card from (Nat.sub_add_cancel (card_le_card ht)).symm,pow_add,
    mul_assoc _ _ ((2:ℝ)^T.card),← mul_pow,show (1/2:ℝ)*2=1 by norm_num,
    one_pow,mul_one,Nat.add_sub_cancel]
  ring

theorem faceValue_eq (h : Calibrated F) (S : Finset I) : faceValue F S = cut F S := by
  rw [faceValue,fair,mul_sum,cut,harvest_eq]
  exact sum_congr rfl fun _ ha => coupon_term h (mem_powerset.mp ha)

theorem faceValue_nn (F : Mark.Field I) (S : Finset I) : 0 ≤ faceValue F S :=
  mul_nonneg (by positivity) (sum_nonneg fun _ _ => coupon_nn ..)

end QXY.Polar
