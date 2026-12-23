module

public import QXY.BoseModel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The canonical basis is complete and every particle number occurs. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Bose

variable {n : ℕ}

theorem number_sector (f : Site n → ℕ) :
    ∃! σ : Sector n (∑ x, f x), ∀ x, (σ.val x).val = f x := by
  let σ : State (∑ x, f x) n := fun x => ⟨f x,by
    have h := single_le_sum (s:=univ) (f:=f) (fun _ _ => Nat.zero_le _) (mem_univ x)
    omega⟩
  refine ⟨⟨σ,rfl⟩,fun _ => rfl,fun τ h => ?_⟩
  exact Subtype.ext (funext fun x => Fin.ext (h x))

theorem sector_nonempty (n k : ℕ) : Nonempty (Sector n k) := by
  let f := fun x : Site n => if x = 0 then k else 0
  have h : (∑ x, f x) = k := by simp [f]
  have hn : Nonempty (Sector n (∑ x, f x)) := ⟨(number_sector f).exists.choose⟩
  rwa [h] at hn

end QXY.Bose
