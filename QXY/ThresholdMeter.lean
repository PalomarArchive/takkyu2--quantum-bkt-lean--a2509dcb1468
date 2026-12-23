module

public import QXY.ColdMeter
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Explicit thermal time for every spin from 196, including half integers. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Polar

open Real QXY.Ray QXY.Rough
variable {m n : ℕ} {S : Finset (Site n)} {c : ℝ}

def thresholdRates (hm : 393/2 ≤ cap m) : Rates m where
  scale := 393/392
  profit := 15509/2000
  share := 64/1000
  ge := by norm_num
  cover := by unfold cap at *; linarith
  bill := by
    have hp : 0 < spin m := by unfold cap at hm; linarith
    have hh : cap m ≤ 393/392*spin m := by unfold cap at *; linarith
    linarith [sq_le_sq₀ (cap_pos m).le (by positivity) |>.mpr hh,sq_nonneg (spin m)]
  margin := by norm_num
  pos := by norm_num

theorem threshold_log {B : ℝ} (hb : 393/2 ≤ B) : log (2*B) ≤ 31/1000*B := by
  have hp : 0 < B := by linarith
  have h := Real.log_le_sub_one_of_pos (show 0 < 2*B/2^9 by positivity)
  rw [Real.log_div (by positivity) (by norm_num),Real.log_pow] at h
  push_cast at h
  linarith [Real.log_two_lt_d9]

theorem threshold_active (hm : 393/2 ≤ cap m) (hc : 13 ≤ c) :
    2 * cap m * exp 41 ≤ exp (c*(3/10/cap m*(thresholdRates hm).share*cap m^2)) := by
  have hp := cap_pos m
  have ht : 3/10/cap m*(thresholdRates hm).share*cap m^2 = 192/10000*cap m := by
    change 3/10/cap m*(64/1000)*cap m^2 = _
    field_simp
    ring
  rw [ht,← log_le_iff_le_exp (by positivity),log_mul (by positivity) (by positivity),log_exp]
  linarith [threshold_log hm,mul_le_mul_of_nonneg_right hc hp.le]

theorem threshold_stay (hm : 393/2 ≤ cap m) (hc : 13 ≤ c) :
    2*cap m*(2*cap m*exp 41)*((2*cap m)^2)^5 ≤ exp (c*(1/100*cap m^2)) := by
  have hp := cap_pos m
  rw [← log_le_iff_le_exp (by positivity),log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity),log_mul (by positivity) (exp_pos 41).ne',
    log_exp,log_pow,log_pow]
  push_cast
  linarith [threshold_log hm,mul_le_mul_of_nonneg_right hc (sq_nonneg (cap m)),
    mul_le_mul_of_nonneg_right hm hp.le]

theorem threshold_meter (hm : 393/2 ≤ cap m) (hc : 13 ≤ c) (h : Sparse S) :
    ∑ σ, exp (∑ x ∈ S, signal (σ x)) * evol m n c σ σ ≤ part m n c := by
  have hp := cap_pos m
  have ha : 1 ≤ 2*cap m := by linarith
  have hb := one_le_mul_of_one_le_of_one_le ha (one_le_exp (by norm_num : (0:ℝ) ≤ 41))
  have hh : 196 ≤ spin m := by unfold cap at hm; linarith
  have ht : (sensor m).Works c := by
    intro j V hv
    exact Tilt.fee_test (thresholdRates hm) (sensor_admissible hh) (by positivity)
      (Tilt.active_bound sensor_bound) hb (Tilt.stay_bound sensor_bound)
      (one_le_mul_of_one_le_of_one_le ha hb) (one_le_pow₀ ha) (Tilt.pin_bound _)
      (by linarith) (threshold_active hm hc) (threshold_stay hm hc) V hv
  simpa only [Real.exp_sum,Tilt.onSites,sensor_sq] using Tilt.second_moment ht h

end QXY.Polar
