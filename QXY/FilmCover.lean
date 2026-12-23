module

public import QXY.FilmRation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Endpoint and timing allowances, including the infinite tail where an ordered placement suffices. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Mosaic

open QXY.Ray QXY.Pulse Real

variable {a b c d k l n i j r s : ℕ} {x y z t h u v q : ℝ}

open Window

def siteBill (x : ℝ) := 6/125*x^2+3/50*x
def exposure (k : ℕ) := exp (-siteBill (k:ℝ))
def tinyLoss : ℝ := 99999999/100000000

def timeShare (k : ℕ) :=
  if k ≤ 26 then tinyLoss else if k ≤ 65 then 94/100 else exp (-(k:ℝ))

def portionCap (k : ℕ) := timeShare k * (exposure (k-26) * exposure (k-26))

theorem exposure_pos (k : ℕ) : 0 < exposure k := exp_pos _
theorem exposure_le (k : ℕ) : exposure k ≤ 1 :=
  exp_le_one_iff.mpr (neg_nonpos.mpr (by unfold siteBill; positivity))
theorem exposure_zero : exposure 0 = 1 := by norm_num [exposure,siteBill]
theorem tiny_bounds : 0 < tinyLoss ∧ tinyLoss ≤ 1 := by norm_num [tinyLoss]

theorem timeShare_pos (k : ℕ) : 0 < timeShare k := by
  unfold timeShare; split_ifs <;> first | exact tiny_bounds.1 | exact exp_pos _ | norm_num

theorem portionCap_pos (k : ℕ) : 0 < portionCap k :=
  mul_pos (timeShare_pos _) (mul_pos (exposure_pos _) (exposure_pos _))

theorem cap_eq (hk : k ≤ 26) : portionCap k = tinyLoss := by
  rw [portionCap,timeShare,ite_eq_left hk,Nat.sub_eq_zero_of_le hk,exposure_zero,mul_one,mul_one]

def exposureBox (k : ℕ) := negExp (12*k^2+15*k) 250
def timeBox (k : ℕ) :=
  if k ≤ 26 then ratio 99999999 100000000 else
  if k ≤ 65 then ratio 94 100 else negExp k 1

def shave (k : ℕ) := (timeBox k).times
  ((exposureBox (k-26)).times (exposureBox (k-26)))

theorem timeBox_ok (k : ℕ) : (timeBox k).Holds (timeShare k) := by
  unfold timeBox timeShare tinyLoss
  split_ifs
  · exact ratio_holds _ (show 0 < 100000000 by decide)
  · exact ratio_holds _ (show 0 < 100 by decide)
  have h := negExp_holds k (show 0 < 1 by decide)
  rw [Nat.cast_one,div_one] at h
  exact h

theorem exposureBox_ok (k : ℕ) : (exposureBox k).Holds (exposure k) := by
  have h := negExp_holds (12*k^2+15*k) (show 0 < 250 by decide)
  unfold exposureBox exposure siteBill
  convert h using 2
  push_cast; ring

theorem shave_ok (k : ℕ) : (shave k).Holds (portionCap k) :=
  (timeBox_ok _).times ((exposureBox_ok _).times (exposureBox_ok _))

end QXY.Mosaic
