module

public import QXY.PanelGauge
public import QXY.HalfBill
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Price the panel at the actual endpoint configurations, with room for the short time interval. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Weave

open QXY.Ray QXY.Rough QXY.Mark QXY.Polar QXY.Cascade QXY.Mosaic

variable {m n d : ℕ} {σ τ : State m n} {x : Site n} {a : Arc n} {b : Bool}
variable {s t : Frame n d} {u : Event (TypeArc n)} {E A : Finset (Moment n)} {j k l : ℕ}
variable {w : List (Arc n)} {c : ℝ}

def duration (m : ℕ) := (61/10)/cap m^2

theorem duration_pos (m : ℕ) : 0 < duration m :=
  div_pos (by norm_num) (pow_pos (cap_pos m) _)

theorem clock_size (m : ℕ) : duration m * cap m^2 = 61/10 :=
  div_mul_cancel₀ _ (pow_pos (cap_pos m) _).ne'

theorem Interior.measured (hm : Size m) (hi : Interior σ τ x) (hc : 999*duration m ≤ c) :
    (program σ τ x).lowReading ≤ Polar.measuredPair (duration m) c σ τ x := by
  let R := program σ τ x
  have hp := cap_pos m
  have hh := duration_pos m
  have ht : 999/1000 ≤ c/(duration m+c) := by rw [le_div_iff₀ (by linarith)]; linarith
  have hl : c/(duration m+c) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  have hv : 2*R.floorZ ≤ mz (σ x)^2/cap m + mz (τ x)^2/cap m := by
    have he := hi.reads hm
    rw [averageSq,div_right_comm,add_div] at he
    unfold R; linarith
  rw [Polar.measuredPair,Polar.signal,Polar.signal,min_eq_left hi.2.1,min_eq_left hi.2.2]
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (read_both R.floor_pos (by positivity) (by positivity) hv) (show 0 ≤ c/(duration m+c)/2 by linarith))
  have hq := R.floor_pos
  have h₁ := Real.log_nonneg (show 1 ≤ Polar.p R.floorZ by unfold Polar.p; linarith)
  have h₂ := mul_le_mul_of_nonneg_right hl (show 0 ≤ 11/10 + Real.log (Polar.p R.floorZ) by linarith)
  change R.lowReading ≤ _
  unfold Book.lowReading Polar.reading
  linarith only [h₂,mul_le_mul_of_nonneg_right ht hq]

theorem Interior.reach_bound (hi : Interior σ τ x) (hc : 999*duration m ≤ c) (r : ℝ) :
    r*reach σ τ x - (r^2/(182/100))*cap m - 294/100 ≤ Polar.measuredPair (duration m) c σ τ x := by
  refine le_trans ?_ (observed_lower hi.2.1 hi.2.2 (duration_pos _) hc)
  have hp := cap_pos m
  rw [sub_le_sub_iff_right,← mul_div_assoc,le_div_iff₀ hp]
  linarith only [reach_square σ τ x,sq_nonneg ((91/100)*reach σ τ x-r*cap m)]

end QXY.Weave
