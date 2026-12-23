module

public import QXY.DeleteRange
public import QXY.IncidentOrder
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Rational checks for a uniform band of chronological deletion estimates. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Polar

open QXY.Mark QXY.Ray

variable {I : Type} {S T : Finset I} {u h x y : ℝ} {i j : I} {t w e : I → ℝ}

variable {F : Mark.Field I} {r : ℝ}


structure Band (x h u : ℝ) (K H D : ℕ) : Prop where
  center : 0 ≤ x
  mesh : 0 ≤ h
  vacant : 0 ≤ u
  cap : x+h*D < 1
  hpos : 0 < H
  hK : K ≤ H
  more : H < D
  low : coversStep x h u K H
  high : coversStep x h u K D

variable {K H D : ℕ}

theorem Band.valid (b : Band x h u K H D) (hs : H ≤ S.card) (hl : S.card ≤ D) :
    coversStep x h u K S.card := by
  exact step_between b.center b.mesh b.cap b.vacant (Nat.cast_nonneg _)
    (by exact_mod_cast b.hpos) (by exact_mod_cast b.hK) (by exact_mod_cast b.more)
    b.low b.high (by exact_mod_cast hs) (by exact_mod_cast hl)

theorem Band.remove (b : Band x h u K H D) (a : Chronology F S t e)
    (hc : |F.c| ≤ x) (hv : F.h ≤ h)
    (hs : H ≤ S.card) (hl : S.card ≤ D) :
    u * ∑ i ∈ S, F.weight (S.erase i) ≤ (S.card-(K:ℝ))*F.weight S := by
  refine a.remove (add_le_add hc (mul_le_mul_of_nonneg_right hv (Nat.cast_nonneg _)))
    ?_ (by exact_mod_cast b.hK.trans hs) b.vacant (b.valid hs hl)
  exact (add_le_add_right (mul_le_mul_of_nonneg_left (by exact_mod_cast hl) b.mesh) _).trans_lt b.cap

end QXY.Polar
