module

public import QXY.UpperSpin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A configuration outside the panels pays for its own removal. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Weave

open QXY.Ray QXY.Rough QXY.Mark QXY.Polar QXY.Cascade QXY.Mosaic

variable {m n d : ℕ} {σ τ : State m n} {x : Site n} {a : Arc n} {b : Bool}
variable {s t : Frame n d} {u : Event (TypeArc n)} {E A : Finset (Moment n)} {j k l : ℕ}
variable {w : List (Arc n)} {c : ℝ}

theorem escaped {a : ℝ} (hm : Size m) (ha : 0 < a) (hc : 999*a ≤ c)
    (h : ¬Interior σ τ x) : 14 ≤ Polar.measuredPair a c σ τ x := by
  have hp := cap_pos m
  have ht : 999/1000 ≤ c/(a+c) := by rw [le_div_iff₀ (by linarith)]; linarith
  by_cases he : gauge (σ x) ≤ 41 ∧ gauge (τ x) ≤ 41
  · refine le_trans ?_ (observed_lower he.1 he.2 ha hc)
    have hb : (31/100:ℝ)^2*cap m ≤ averageSq σ τ x / cap m := by
      rw [le_div_iff₀ hp,mul_assoc,← sq]
      exact (lt_of_not_ge (fun hv => h ⟨hv,he⟩)).le
    linarith [hm.lower]
  have hv : 41-11/10 ≤ Polar.signal (σ x)+Polar.signal (τ x) := by
    rcases not_and_or.mp he with h'|h'
    · have hu : Polar.signal (σ x) = 41 := min_eq_right (lt_of_not_ge h').le
      linarith only [hu,Polar.signal_floor (τ x)]
    have hu : Polar.signal (τ x) = 41 := min_eq_right (lt_of_not_ge h').le
    linarith only [hu,Polar.signal_floor (σ x)]
  exact le_trans (by norm_num : (14:ℝ) ≤ (999/1000/2)*(41-11/10))
    (mul_le_mul (by linarith) hv (by norm_num) (by linarith))

end QXY.Weave
