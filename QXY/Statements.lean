module

public import QXY.BoundaryLaw
public import QXY.Casimir
public import QXY.Cartesian
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Assemble all the checks on the site operators and zero-field Hamiltonian. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY

open Filter Topology

theorem faithful_model : ModelFaithfulness := by
  refine ⟨fun m => ?_,fun m n => ?_⟩
  · unfold spin
    exact ⟨by positivity,by ring⟩
  exact ⟨⟨0⟩,card_site n,card_bond n,card_state m n,tip_ne,fun _ _ => ordered_bond,
    reverse_impossible,fun _ _ => ladder_comm m,
    fun x => ⟨commutator_z m x,commutator_pm m x,casimir m x⟩,
    fun J hJ => ⟨H_symm m n J,H_nonzero hJ m n,H_bonds m n J⟩⟩

end QXY
