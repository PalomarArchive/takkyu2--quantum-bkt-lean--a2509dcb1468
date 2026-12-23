module

public import QXY.Positive
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Positivity and transpose rules for the physical creation and hopping matrices. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Bose

open Matrix

variable {n : ℕ}

theorem create_nn (m : ℕ) (x : Site n) : PositiveEntries (create m x) := by
  intro σ τ
  rw [create,of_apply]
  split
  · exact Real.sqrt_nonneg _
  exact le_rfl

theorem move_nn (m : ℕ) (x y : Site n) : PositiveEntries (move m x y) :=
  (create_nn m x).mul (create_nn m y).transpose

@[simp] theorem move_t (m : ℕ) (x y : Site n) : (move m x y)ᵀ = move m y x := by
  simp [move]

@[simp] theorem well_t (m ν : ℕ) (x : Site n) : (well m ν x)ᵀ = well m ν x := by
  simp [well]

end QXY.Bose
