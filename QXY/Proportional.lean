module

public import QXY.Coupon
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A bounded proportional payout with an exact-average correction when the denominator is small. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Polar

open QXY.Mark

variable {I : Type} {F : Mark.Field I} {S T : Finset I} {e t : I → ℝ}

def fraction (a b : ℝ) := if 0 < b then min 2 (a/b) else 1

variable {a b d : ℝ}

theorem fraction_nn (ha : 0 ≤ a) (b : ℝ) : 0 ≤ fraction a b := by
  rw [fraction]; split <;> first | exact zero_le_one | apply le_min <;> positivity

theorem fraction_bound (a b : ℝ) : fraction a b ≤ 2 := by
  rw [fraction]; split
  · exact min_le_left ..
  norm_num

theorem fraction_ge (h : b ≤ a) : 1 ≤ fraction a b := by
  rw [fraction]; split
  next hb => exact le_min (by norm_num) ((one_le_div hb).mpr h)
  exact le_rfl

theorem fraction_safe (ha : 0 ≤ a) (b : ℝ) : fraction a b * b ≤ a := by
  rw [fraction]; split
  next hb => exact (le_div_iff₀ hb).mp (min_le_right ..)
  rw [one_mul]
  exact le_trans (le_of_not_gt ‹_›) ha

theorem fraction_close (ha : 0 ≤ a) (hb : (1-d)*a ≤ b) (hd : 0 ≤ d) (he : d ≤ 1/2) :
    fraction a b*b = a ∧ (1-d)*fraction a b ≤ 1 := by
  have hh : a ≤ 2*b := by linarith [mul_le_mul_of_nonneg_right he ha]
  rw [fraction]
  split
  next h =>
    rw [min_eq_right ((div_le_iff₀ h).mpr hh),div_mul_cancel₀ _ h.ne',
      ← mul_div_assoc,div_le_one h]
    exact ⟨rfl,hb⟩
  rw [one_mul,mul_one]
  constructor <;> linarith

def matched (F : Mark.Field I) (S : Finset I) := fraction (F.weight S) (faceValue F S)

theorem matched_nn (F : Mark.Field I) (S : Finset I) : 0 ≤ matched F S :=
  fraction_nn (F.nonnegative _) _

theorem matched_close (h : Calibrated F) (hb : debt S.card 0 ≤ d)
    (hd : d ≤ 1/2) :
    matched F S * faceValue F S = F.weight S ∧ (1-d)*matched F S ≤ 1 := by
  have hp : 0 ≤ debt S.card 0 := by unfold debt; positivity
  apply fraction_close (F.nonnegative _) _ (hp.trans hb) hd
  rw [faceValue_eq h]
  exact (mul_le_mul_of_nonneg_right (sub_le_sub_left hb _) (F.nonnegative _)).trans (h.lower _)

theorem matched_cap (F : Mark.Field I) (S T : Finset I) :
    matched F S * coupon F T ≤ (3/2:ℝ)^800 := by
  refine le_trans (mul_le_mul (fraction_bound _ _) (coupon_bound F T) (coupon_nn ..) (by norm_num)) ?_
  refine le_trans (b:=(3/2:ℝ)^246) (by norm_num) (pow_le_pow_right₀ (by norm_num) (by decide))

end QXY.Polar
