module

public import QXY.BlockHeat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Grand partition function and unnormalized correlator are the sums over all canonical traces. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Bose

open Matrix NormedSpace

variable {m n k ν : ℕ} {β s : ℝ}

theorem bare_tickets (hs : Height m ν s) (hb : 0 ≤ β) (σ τ : State m n) :
    HasSum (ticket ν s β (standard n) σ τ) (exp (bath m n ν β) σ τ) := by
  simpa only [unit_factors,mul_one,field_standard] using ticket_sum hs hb (standard_slots n)
    (show ∀ a, 0 ≤ pureRate n a from fun _ => zero_le_one) σ τ

theorem heat_below (h : m ≤ k) (n ν : ℕ) (hb : 0 ≤ β) :
    Below h (exp (bath m n ν β)) (exp (bath k n ν β)) := by
  intro σ τ
  have hs := high_self k ν
  exact hasSum_le (fun p => mul_le_mul_of_nonneg_left (below_run h hs (standard_slots n)
    (script p) σ τ) (prefactor_nn hb ..)) (bare_tickets (hs.drop h) hb σ τ)
    (bare_tickets hs hb (extend h σ) (extend h τ))

def massAt (n ν : ℕ) (β : ℝ) (m : ℕ) (σ : State m n) := exp (bath m n ν β) σ σ

theorem mass_growing (n ν : ℕ) (hb : 0 ≤ β) : Growing (massAt n ν β) :=
  ⟨fun m σ => (bath_metz m n ν hb).heat σ σ,fun h σ => heat_below h n ν hb σ σ⟩

theorem mass_stable (n ν : ℕ) (β : ℝ) :
    Stabilizes (massAt n ν β) (fun k => (sectorHeat n k ν β).trace) := by
  intro k m h
  rw [level,← inBox_sum h]
  dsimp only [Matrix.trace,diag_apply]
  exact sum_congr rfl fun σ _ => real_heat_restricts h n ν β σ σ

theorem grand_fock (n ν : ℕ) (hb : 0 < β) :
    HasSum (fun k => (sectorHeat n k ν β).trace) (grand n ν β) :=
  (mass_growing n ν hb.le).sectors (mass_stable n ν β) (grand_limit n ν hb)

def numeratorAt (ν : ℕ) (β : ℝ) (x : Site n) (m : ℕ) (σ : State m n) :=
  (exp (bath m n ν β) * move m 0 x) σ σ

theorem numerator_growing (ν : ℕ) (hb : 0 ≤ β) (x : Site n) :
    Growing (numeratorAt ν β x) := by
  refine ⟨fun m σ => ((bath_metz m n ν hb).heat.mul (move_nn m 0 x)) σ σ,?_⟩
  intro m k h σ
  exact (heat_below h n ν hb).mul (below_move h 0 x) (bath_metz k n ν hb).heat
    (move_nn m 0 x) (move_nn k 0 x) σ σ

theorem numerator_stable (ν : ℕ) (β : ℝ) (x : Site n) :
    Stabilizes (numeratorAt ν β x) (fun k => (sectorHeat n k ν β * sectorMove k 0 x).trace) := by
  intro k m h
  rw [level,← inBox_sum h]
  dsimp only [Matrix.trace,diag_apply]
  exact sum_congr rfl fun σ _ => (real_heat_restricts h n ν β).mul (move_restricts h 0 x)
    ((hamiltonian_preserves m n ν).smul (-β)).heat σ σ

theorem numerator_fock (ν : ℕ) (hb : 0 < β) (x : Site n) :
    HasSum (fun k => (sectorHeat n k ν β * sectorMove k 0 x).trace)
      (green ν β x * grand n ν β) :=
  (numerator_growing ν hb.le x).sectors (numerator_stable ν β x) (numerator_limit ν hb x)

end QXY.Bose
