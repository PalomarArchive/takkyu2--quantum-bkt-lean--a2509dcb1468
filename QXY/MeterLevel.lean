module

public import QXY.MeterShape
public import QXY.GateChecks
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Magnetization at a ladder midpoint and the two neighboring readings. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Polar

open Real

variable {x w v B r : ℝ}

def mid (x v w : ℝ) := (reading (x+v+w)+reading (x+v-w))/2
def diff (x v w : ℝ) := (reading (x+v+w)-reading (x+v-w))/2

structure Level (x v w B r : ℝ) : Prop where
  large : 196 ≤ B
  lower : 0 ≤ x+v-w
  upper : 0 ≤ x+v+w
  eq : x = w^2*B
  err : v = 1/(4*B)
  nn : 0 ≤ r
  amp_sq : r^2 = B^2*(1-w^2)

namespace Level

variable (h : Level x v w B r)
include h

theorem pos : 0 < B := by linarith [h.large]
theorem nz : 0 ≤ x := (mul_nonneg (sq_nonneg w) h.pos.le).trans_eq h.eq.symm
theorem tiny : 0 ≤ v ∧ v ≤ 1/750 := by
  have hb := h.pos
  rw [h.err]
  exact ⟨by positivity,(div_le_div_of_nonneg_left zero_le_one (by norm_num)
    (by linarith [h.large]))⟩

theorem diff_est : (diff x v w)^2 ≤ (slope x*w)^2 := by
  rcases le_total 0 w with hw|hw
  · have he := p_step h.nz h.tiny.1 h.tiny.2 hw h.lower
    exact pow_le_pow_left₀ he.1 he.2 2
  have he := p_step h.nz h.tiny.1 h.tiny.2 (neg_nonneg.mpr hw) (by rw [sub_neg_eq_add]; exact h.upper)
  have hh := pow_le_pow_left₀ he.1 he.2 2
  rw [← sub_eq_add_neg,sub_neg_eq_add,mul_neg,neg_sq,← neg_sub,neg_div,neg_sq] at hh
  exact hh

theorem prod_readings :
    p x - 1/500 ≤ exp ((log (p (x+v+w)) + log (p (x+v-w)))/2) := by
  have he : w^2*196 ≤ x := h.eq ▸ mul_le_mul_of_nonneg_left h.large (sq_nonneg _)
  apply le_of_pow_le_pow_left₀ (n := 2) (by norm_num) (by positivity)
  rw [sq (exp _),← exp_add,add_halves,exp_add,exp_log (p_ok h.upper),exp_log (p_ok h.lower)]
  have hv := h.tiny.1
  have hx := h.nz
  unfold p
  nlinarith [mul_nonneg hv hx,sq_nonneg v]

theorem exp_est :
    (p x - 1/500)*exp (549/500-19/20*x) ≤ exp (-mid x v w) := by
  refine (mul_le_mul_of_nonneg_right h.prod_readings (exp_pos _).le).trans ?_
  rw [← exp_add,exp_le_exp,mid,reading,reading]
  linarith [h.tiny.2]

theorem near_tip (hx : x ≤ 41/10) : 71/250 ≤ (3/10/B)*(24/25)*r := by
  have hb := h.pos
  have he : w^2*196 ≤ x := h.eq ▸ mul_le_mul_of_nonneg_left h.large (sq_nonneg _)
  have hh : 247/250*B ≤ r := by
    apply le_of_sq_le_sq _ h.nn
    rw [h.amp_sq,mul_pow]
    rw [mul_comm (B^2)]
    exact mul_le_mul_of_nonneg_right (by norm_num; linarith) (sq_nonneg B)
  field_simp
  linarith

end Level

end QXY.Polar
