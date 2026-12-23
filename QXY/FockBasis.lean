module

public import QXY.Sectors
public import QXY.Ceiling
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Embedding a canonical sector into any sufficiently large box of occupations. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Bose

open Matrix

variable {n m k : ℕ}

theorem count_extend (h : k ≤ m) (σ : State k n) : count (extend h σ) = count σ := rfl

theorem bounded_range (h : k ≤ m) (ρ : State m n) (hb : ∀ x, (ρ x).val < k+2) :
    ∃ σ : State k n, extend h σ = ρ := by
  refine ⟨fun x => ⟨(ρ x).val,hb x⟩,?_⟩
  exact funext fun _ => Fin.ext rfl

def inBox (h : k ≤ m) (σ : Sector n k) := extend h σ.val

theorem inBox_inj (h : k ≤ m) : Function.Injective (inBox (n:=n) h) :=
  (extend_inj h).comp Subtype.val_injective

theorem inBox_count (h : k ≤ m) (σ : Sector n k) : count (inBox h σ) = k := σ.property

theorem inBox_full (h : k ≤ m) (ρ : State m n) (hρ : count ρ = k) :
    ∃ σ : Sector n k, inBox h σ = ρ := by
  obtain ⟨σ,rfl⟩ := bounded_range h ρ (fun x => by
    have h' : (ρ x).val ≤ count ρ := single_le_sum (f:=fun y => (ρ y).val)
      (fun _ _ => Nat.zero_le _) (mem_univ x)
    omega)
  exact ⟨⟨σ,hρ⟩,rfl⟩

theorem inBox_sum {R : Type} [AddCommMonoid R] (h : k ≤ m) (f : State m n → R) :
    ∑ σ : Sector n k, f (inBox h σ) = ∑ ρ : State m n with count ρ = k, f ρ := by
  refine sum_bij (fun σ _ => inBox h σ)
    (fun σ _ => mem_filter.mpr ⟨mem_univ _,inBox_count h σ⟩)
    (fun _ _ _ _ he => inBox_inj h he) (fun ρ hρ => ?_) (fun _ _ => rfl)
  obtain ⟨σ,hσ⟩ := inBox_full h ρ (mem_filter.mp hρ).2
  exact ⟨σ,mem_univ _,hσ⟩

theorem count_sum {R : Type} [AddCommMonoid R] (h : k ≤ m) (f : State m n → R)
    (hf : ∀ ρ, count ρ ≠ k → f ρ = 0) :
    (∑ ρ, f ρ) = ∑ σ : Sector n k, f (inBox h σ) := by
  rw [inBox_sum]
  exact (sum_subset (filter_subset _ _) fun ρ hρ hu =>
    hf _ fun he => hu (mem_filter.mpr ⟨hρ,he⟩)).symm

end QXY.Bose
