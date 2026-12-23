module

public import QXY.ColdMeter
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Uniform endpoint control below cap 700 with a slightly longer total thermal time. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Polar

open Real QXY.Ray QXY.Rough
variable {m n : ℕ} {S : Finset (Site n)} {c : ℝ}

def middleRates (hm : 500 ≤ cap m) : Rates m where
  scale := 1000/999
  profit := 79/10
  share := 209/1000
  ge := by norm_num
  cover := by unfold cap at *; linarith
  bill := by
    have hp : 0 < spin m := by unfold cap at hm; linarith
    have hh : cap m ≤ 1000/999*spin m := by unfold cap at *; linarith
    linarith [sq_le_sq₀ (cap_pos m).le (by positivity) |>.mpr hh,sq_nonneg (spin m)]
  margin := by norm_num
  pos := by norm_num

theorem middle_log {B : ℝ} (hb : 500 ≤ B) : log (2*B) ≤ 15/1000*B := by
  have hp : 0 < B := by linarith
  have h := Real.log_le_sub_one_of_pos (show 0 < 2*B/2^10 by positivity)
  rw [Real.log_div (by positivity) (by norm_num),Real.log_pow] at h
  push_cast at h
  linarith [Real.log_two_lt_d9]

theorem middle_active (hm : 500 ≤ cap m) (hc : 8/5 ≤ c) :
    2 * cap m * exp 41 ≤ exp (c*(3/10/cap m*(middleRates hm).share*cap m^2)) := by
  have hp := cap_pos m
  have ht : 3/10/cap m*(middleRates hm).share*cap m^2 = 627/10000*cap m := by
    change 3/10/cap m*(209/1000)*cap m^2 = _
    field_simp
    ring
  rw [ht,← log_le_iff_le_exp (by positivity),log_mul (by positivity) (by positivity),log_exp]
  linarith [middle_log hm,mul_le_mul_of_nonneg_right hc hp.le]

theorem middle_stay (hm : 500 ≤ cap m) (hc : 8/5 ≤ c) :
    2*cap m*(2*cap m*exp 41)*((2*cap m)^2)^5 ≤ exp (c*(1/100*cap m^2)) := by
  have hp := cap_pos m
  rw [← log_le_iff_le_exp (by positivity),log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity),log_mul (by positivity) (exp_pos 41).ne',
    log_exp,log_pow,log_pow]
  push_cast
  linarith [middle_log hm,mul_le_mul_of_nonneg_right hc (sq_nonneg (cap m)),
    mul_le_mul_of_nonneg_right hm hp.le]

theorem middle_meter (hm : 500 ≤ cap m) (hc : 8/5 ≤ c) (h : Sparse S) :
    ∑ σ, exp (∑ x ∈ S, signal (σ x)) * evol m n c σ σ ≤ part m n c := by
  have hp := cap_pos m
  have ha : 1 ≤ 2*cap m := by linarith
  have hb := one_le_mul_of_one_le_of_one_le ha (one_le_exp (by norm_num : (0:ℝ) ≤ 41))
  have hh : 196 ≤ spin m := by unfold cap at hm; linarith
  have ht : (sensor m).Works c := by
    intro j V hv
    exact Tilt.fee_test (middleRates hm) (sensor_admissible hh) (by positivity)
      (Tilt.active_bound sensor_bound) hb (Tilt.stay_bound sensor_bound)
      (one_le_mul_of_one_le_of_one_le ha hb) (one_le_pow₀ ha) (Tilt.pin_bound _)
      (by linarith) (middle_active hm hc) (middle_stay hm hc) V hv
  simpa only [Real.exp_sum,Tilt.onSites,sensor_sq] using Tilt.second_moment ht h

end QXY.Polar
