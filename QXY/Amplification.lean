module

public import QXY.WidthBounds
public import QXY.UniformShare
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Control the mixture at bounded shifts by a scalar exponential inequality at the endpoint. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Pulse

open Real
variable {p s w c x y z r v a b : ℝ}

theorem fraction (x : ℝ) : table.secondary x ≤ 14/1000 * table.primary x := by
  have ha := table_wide
  have hb := table_slim
  have hh := table.uniform_share correct wide_live slim_live slim_limit (by linarith)
    (by linarith) (by linarith) (by decide) x
  rw [show (14:ℝ)/1000 = 5/4*(table.peak/10000) from
    (show (14:ℝ)/1000 = 5/4*((112:ℕ)/10000:ℝ) by norm_num)]
  exact hh

theorem exp_support (x y : ℝ) : Real.exp x * (y-x+1) ≤ Real.exp y := by
  refine (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (Real.exp_pos x).le).trans_eq ?_
  rw [← Real.exp_add,add_sub_cancel]

theorem inside_chord (hr : 0 ≤ r) (hv : r ≤ v) (z : ℝ) :
    v*(Real.exp (r*z)-1) ≤ r*(Real.exp (v*z)-1) := by
  have hh := exp_support (r*z) 0
  rw [Real.exp_zero] at hh
  linarith only [mul_le_mul_of_nonneg_left hh (sub_nonneg.mpr hv),
    mul_le_mul_of_nonneg_left (exp_support (r*z) (v*z)) hr]

theorem exp_middle (hp : 0 ≤ p) (hr : 0 ≤ r) (hv : r ≤ v) (hv' : 0 < v)
    (he : Real.exp (v*s)+p*Real.exp (v*w) ≤ 1+p) :
    Real.exp (r*s)+p*Real.exp (r*w) ≤ 1+p := by
  apply le_of_mul_le_mul_left _ hv'
  linarith only [inside_chord hr hv s,mul_le_mul_of_nonneg_left (inside_chord hr hv w) hp,
    mul_le_mul_of_nonneg_left he hr]

theorem amp (hp : 0 ≤ p) (hr : 0 ≤ r) (hv : r ≤ v) (hv' : 0 < v)
    (hs : s ≤ a) (hw : w ≤ b) (hb : c ≤ b)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hd : y ≤ p*x)
    (he : Real.exp (v*(a-c))+p*Real.exp (v*(b-c)) ≤ 1+p) :
    Real.exp (r*s)*x+Real.exp (r*w)*y ≤ Real.exp (r*c)*(x+y) := by
  refine (add_le_add
    (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs hr)) hx)
    (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hw hr)) hy)).trans ?_
  have h₁ := exp_middle hp hr hv hv' he
  have h₂ := Real.one_le_exp_iff.mpr (mul_nonneg hr (sub_nonneg.mpr hb))
  have h₃ : Real.exp (r*(a-c))*x+Real.exp (r*(b-c))*y ≤ x+y := by
    linarith only [mul_le_mul_of_nonneg_right h₁ hx,
      mul_le_mul_of_nonneg_left hd (sub_nonneg.mpr h₂)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h₃ (Real.exp_pos _).le)
  rw [mul_add,← mul_assoc,← mul_assoc (Real.exp (r*c)),← Real.exp_add,← Real.exp_add,
    show r*c+r*(a-c)=r*a by ring,show r*c+r*(b-c)=r*b by ring]

end QXY.Pulse
