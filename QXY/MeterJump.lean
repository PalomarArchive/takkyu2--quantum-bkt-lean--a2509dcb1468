module

public import QXY.MeterLevel
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Cancellation of the amplitude deficit with the square of the tilt increment. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Polar

open Real

variable {x w v B r : ℝ}

def charge (x w : ℝ) := (1-slope x^2)/2*w^2

namespace Level

variable (h : Level x v w B r)
include h

theorem cosh_shift :
    cosh (diff x v w) * r ≤ B * exp (-(charge x w)) := by
  have hb := h.pos
  have hr : r ≤ B * exp (-(w^2)/2) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [h.amp_sq,mul_pow,sq (exp _),← exp_add,add_halves]
    have hh : 1-w^2 ≤ exp (-(w^2)) := by linarith [add_one_le_exp (-(w^2))]
    exact mul_le_mul_of_nonneg_left hh (sq_nonneg _)
  have he := mul_le_mul (cosh_le_exp_half_sq (diff x v w)) hr h.nn (exp_pos _).le
  apply he.trans
  rw [mul_left_comm,← exp_add]
  refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) hb.le
  rw [charge]
  linarith [h.diff_est]

theorem positive_rate : 0 ≤ 1-slope x^2 := by
  have hp := p_ge h.nz
  have ht : 0 ≤ 599/1000/p x := div_nonneg (by norm_num) (by linarith)
  have hv : 599/1000/p x ≤ 19/20 := by
    rw [div_le_iff₀ (by linarith)]; linarith
  unfold slope
  nlinarith

theorem left_charge : deduction x ≤ (B-1/2)*charge x w := by
  rw [deduction,charge,h.eq]
  have hh := h.positive_rate
  rw [h.eq] at hh
  have ha := mul_nonneg hh (sq_nonneg w)
  linarith only [ha,mul_le_mul_of_nonneg_right h.large ha]

theorem right_charge :
    slack x ≤ (3/10/B)*(24/25)*r*exp (-mid x v w) := by
  have hr := h.nn
  have hb := h.pos
  rcases le_total x (41/10) with hx|hx
  · have hv : 0 ≤ p x-1/500 := by linarith [p_ge h.nz]
    refine (budget_range h.nz hx).trans ?_
    rw [margin,mul_assoc]
    exact mul_le_mul (h.near_tip hx) h.exp_est (by positivity) (by positivity)
  exact (budget_tail hx).trans (by positivity)

theorem single_step :
    (1+3/10/B)*cosh (diff x v w)*r ≤ B-1/2+(3/10/B)*(24/25)*r*exp (-mid x v w) := by
  have hp := h.pos
  have hz : 0 ≤ charge x w := mul_nonneg (div_nonneg h.positive_rate (by norm_num)) (sq_nonneg _)
  have he := one_le_exp hz
  have hh := h.right_charge
  rw [slack] at hh
  have hr : B+3/10 ≤
      (B-1/2+(3/10/B)*(24/25)*r*exp (-mid x v w))*exp (charge x w) := by
    rw [add_mul]
    linarith only [hh,h.left_charge,
      mul_le_mul_of_nonneg_left (add_one_le_exp (charge x w)) (by linarith [h.large] : 0 ≤ B-1/2),
      le_mul_of_one_le_right (show 0 ≤ 3/10/B*(24/25)*r*exp (-mid x v w) by
        have := h.nn; positivity) he]
  rw [mul_assoc]
  refine (mul_le_mul_of_nonneg_left h.cosh_shift (by positivity)).trans ?_
  rw [← mul_assoc,exp_neg,← div_eq_mul_inv,div_le_iff₀ (exp_pos _),add_mul,one_mul,
    div_mul_cancel₀ _ hp.ne']
  exact hr

end Level

end QXY.Polar
