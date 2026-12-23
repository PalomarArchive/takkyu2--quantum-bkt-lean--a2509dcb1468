module

public import QXY.UpperSpin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Tangent inequality for the logarithmic spin meter at a panel endpoint. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Weave

open QXY.Ray QXY.Rough QXY.Mark QXY.Polar QXY.Cascade QXY.Mosaic

variable {m n d : ℕ} {σ τ : State m n} {x : Site n} {a : Arc n} {b : Bool}
variable {s t : Frame n d} {u : Event (TypeArc n)} {E A : Finset (Moment n)} {j k l : ℕ}
variable {w : List (Arc n)} {c : ℝ}

open Real
variable {v z y r : ℝ}

theorem log_tangent (hz : 0 ≤ z) (hy : 0 ≤ y) :
    log (Polar.p y) - log (Polar.p z) ≤ (3/5) * (y-z) / Polar.p z := by
  have hp : 0 < Polar.p z := by unfold Polar.p; positivity
  have hq : 0 < Polar.p y := by unfold Polar.p; positivity
  rw [← log_div hq.ne' hp.ne']
  apply (log_le_sub_one_of_pos (div_pos hq hp)).trans
  rw [div_sub_one hp.ne']
  apply le_of_eq
  unfold Polar.p
  ring

theorem read_both (hz : 0 ≤ z) (hy : 0 ≤ y) (hv : 0 ≤ v) (h : 2*z ≤ y+v) :
    2 * Polar.reading z ≤ Polar.reading y + Polar.reading v := by
  have hp : 1 ≤ Polar.p z := by unfold Polar.p; linarith
  have he := add_le_add (log_tangent hz hy) (log_tangent hz hv)
  rw [← add_div] at he
  have hf := div_le_self (show (0:ℝ) ≤ 3/5*(y-z) + 3/5*(v-z) by linarith) hp
  unfold Polar.reading
  linarith only [he.trans hf,h]

theorem Interior.reads (hi : Interior σ τ x) (hm : Size m) :
    (program σ τ x).floorZ ≤ averageSq σ τ x / cap m := by
  have he : (program σ τ x).panel.lower ≤ |(Mark.phase σ τ x).c| :=
    (Book.library.spec hi.center).2.1
  have hp := cap_pos m
  have hh := pow_le_pow_left₀ (show 0 ≤ (program σ τ x).panel.lower
    by unfold Panel.lower; positivity) he 2
  rw [sq_abs] at hh
  rw [le_div_iff₀ hp,Book.floorZ]
  apply le_trans _ (mid_sq σ τ x)
  rw [mul_comm _ ((program σ τ x).panel.lower^2),mul_assoc,sq (cap m)]
  exact mul_le_mul hh (mul_le_mul_of_nonneg_right hm.lower hp.le) (by positivity) (sq_nonneg _)

theorem low_floor (R : Book) : -11/10 ≤ R.lowReading := by
  have hh := R.floor_pos
  have he := log_le_sub_one_of_pos (show 0 < Polar.p R.floorZ by unfold Polar.p; positivity)
  unfold Book.lowReading Polar.p
  unfold Polar.p at he
  linarith only [he,hh]

end QXY.Weave
