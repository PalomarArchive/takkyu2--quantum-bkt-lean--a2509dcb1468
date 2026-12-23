module

public import QXY.MassDef

/-! Exponential and algebraic regions for the same fixed interaction. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY

open Filter Topology

theorem phases_disjoint (m : ℕ) (J β : ℝ) (i : Bool) :
    ¬ (massivePhase m J β i ∧ criticalPhase m J β i) :=
  fun h => h.1.1.ne' h.2.1

end QXY
