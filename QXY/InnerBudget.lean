module

public import QXY.InnerPace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Combine the two spectral inequalities to fund each annular increment. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Rings

open QXY.Ray

variable {m h r n : ℕ} {x y u v : Plane} {z a b : ℝ}
variable {f g : Plane → ℝ} {L w : ℝ}
variable {y' u' : ℝ}

variable (H : InnerStep m z y')
include H

theorem InnerStep.pos : 0 < y' := H.start.trans_lt H.rise
theorem InnerStep.less : z^2 < y'^2 := by nlinarith [H.start,H.rise]
theorem InnerStep.low : z^2 < 1 := H.less.trans (by linarith [H.small])
theorem InnerStep.high : y' < 1 := by nlinarith [H.small]

theorem InnerStep.slope :
    z^2+2*m*(y'^2-z^2) ≤ 7/5 := by
  have ht := mul_le_mul_of_nonneg_left H.bound (Nat.cast_nonneg (α:=ℝ) m)
  by_cases hm : m = 0
  · rw [hm,Nat.cast_zero]
    linarith [H.low]
  rw [← mul_assoc (m:ℝ) (share m)] at ht
  rw [share,show (m:ℝ)*(7/(12*m))=7/12 by field_simp] at ht
  linarith only [ht,sq_nonneg (7*z^2-3)]

omit H in
theorem pitch_share (m : ℕ) : share m ^2 * (7/5) ≤ pitch m ^2 := by
  rcases m.eq_zero_or_pos with he|he
  · simp [he,share,pitch]
  unfold share pitch
  field_simp
  norm_num

theorem InnerStep.quadratic :
    (y'^2-z^2)^2 ≤ (1-z^2)*(share m*(y'^2-z^2) + pitch m^2*(y'^2*(1-y'^2))) := by
  have hs : 0 ≤ share m := by unfold share; positivity
  have ha := H.less.le
  have hb : z^2 ≤ 2/5 := ha.trans H.small.le
  have hc := sub_nonneg.mpr H.low.le
  have h₁ : y'^2-z^2-(1-z^2)*share m ≤ share m*(z^2*(1-z^2)) := by
    linarith only [H.bound]
  have h₂ := mul_le_mul h₁ H.bound (sub_nonneg.mpr ha)
    (mul_nonneg hs (mul_nonneg (sq_nonneg _) hc))
  have h₃ : share m ^2*(1+z^2) ≤ pitch m ^2 :=
    (mul_le_mul_of_nonneg_left (show 1+z^2 ≤ 7/5 by linarith) (sq_nonneg _)).trans (pitch_share _)
  have h₄ : z^2*(1-z^2) ≤ y'^2*(1-y'^2) := by
    linarith only [mul_nonneg (sub_nonneg.mpr ha) (show 0 ≤ 1-z^2-y'^2 by linarith [H.small])]
  have h₅ := mul_le_mul h₃ h₄ (mul_nonneg (sq_nonneg _) hc) (sq_nonneg _)
  linarith only [h₂,mul_le_mul_of_nonneg_left h₅ hc]

theorem InnerStep.cost (u v : ℝ) :
    (z^2*u+(y'^2-z^2)*v)^2 ≤ z^2*u^2 +
      (share m*(y'^2-z^2)+pitch m^2*(y'^2*(1-y'^2)))*v^2 := by
  apply le_of_mul_le_mul_left _ (sub_pos.mpr H.low)
  linarith only [sq_nonneg (z*((1-z^2)*u-(y'^2-z^2)*v)),
    mul_le_mul_of_nonneg_right H.quadratic (sq_nonneg v)]

end QXY.Rings
