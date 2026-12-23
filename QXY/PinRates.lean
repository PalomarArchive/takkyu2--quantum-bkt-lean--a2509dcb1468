module

public import QXY.Pinning
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Two pressure estimates. The second one keeps explicit constants on the entire half-line starting at unit time. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Polar

structure Rates (m : ℕ) where
  scale : ℝ
  profit : ℝ
  share : ℝ
  ge : 1 ≤ scale
  cover : cap m ≤ scale * spin m
  bill : profit * cap m ^ 2 + 40*((scale^2-1)*cap m^2) ≤ 8*spin m^2
  margin : 8*(24/25)+share < profit-1/100
  pos : 0 < share

variable {m : ℕ}

theorem Rates.cost_nn (r : Rates m) : 0 ≤ r.scale^2-1 :=
  sub_nonneg.mpr (one_le_pow₀ r.ge)

def basicRates (hm : 196 ≤ spin m) : Rates m where
  scale := 393/392
  profit := 31/4
  share := 1/100
  ge := by norm_num
  cover := by unfold cap; linarith
  bill := by
    have hp : 0 < spin m := by linarith
    have hh : cap m ≤ 393/392*spin m := by unfold cap; linarith
    linarith [sq_le_sq₀ (cap_pos m).le (by positivity) |>.mpr hh,sq_nonneg (spin m)]
  margin := by norm_num
  pos := by norm_num

def coldRates (hm : 700 ≤ cap m) : Rates m where
  scale := 1400/1399
  profit := 793/100
  share := 47/200
  ge := by norm_num
  cover := by unfold cap at *; linarith
  bill := by
    have hp : 0 < spin m := by unfold cap at hm; linarith
    have hh : cap m ≤ 1400/1399*spin m := by unfold cap at *; linarith
    linarith [sq_le_sq₀ (cap_pos m).le (by positivity) |>.mpr hh,sq_nonneg (spin m)]
  margin := by norm_num
  pos := by norm_num

end QXY.Polar
