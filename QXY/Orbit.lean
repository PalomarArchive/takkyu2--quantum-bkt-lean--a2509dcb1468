module

public import QXY.SymTrace
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Computing a symmetrized trace by one representative per permutation orbit. -/

@[expose] public section
noncomputable section

open Classical Finset Equiv Matrix

namespace QXY

variable {D P K : Type} [Fintype D] [DecidableEq D] [Fintype P] [DecidableEq P]
  [Field K] [CharZero K] {k : ℕ}

theorem orbit_sum (f : Multi k D → P) (hf : Function.Surjective f)
    (h : ∀ x y, f x = f y ↔ ∃ p : Perm (Fin k), x = y ∘ p) (g : P → K) :
    symTr k (diagonal (g ∘ f)) = ∑ a, g a := by
  rw [symTr_apply, sum_comm, ← sum_fiberwise_of_maps_to (g := f)
    (t := univ) (fun _ _ => mem_univ _), Finset.mul_sum]
  refine sum_congr rfl fun a _ => ?_
  obtain ⟨z,hz⟩ := hf a
  let s := univ.filter (fun x => f x = a)
  have he (x : Multi k D) (hx : x ∈ s) :
      ∑ p : Perm (Fin k), diagonal (g ∘ f) x (x ∘ p) =
      ∑ p : Perm (Fin k), if x = z ∘ p then g a else 0 := by
    have hxa := (mem_filter.mp hx).2
    obtain ⟨q,hq⟩ := (h x z).mp (hxa.trans hz.symm)
    refine Fintype.sum_equiv (Equiv.mulLeft q) _ _ fun p => ?_
    rw [diagonal_apply, Function.comp_apply,hxa]
    have ht : x ∘ p = z ∘ (Equiv.mulLeft q) p := by rw [hq]; rfl
    rw [ht]
  rw [sum_congr (s₁ := s) rfl he, sum_comm]
  have ht (p : Perm (Fin k)) : ∑ x ∈ s, (if x = z ∘ p then g a else 0) = g a := by
    rw [sum_ite_eq' s]
    exact ite_eq_left (show z ∘ p ∈ s from mem_filter.mpr ⟨mem_univ _, ((h _ z).mpr ⟨p,rfl⟩).trans hz⟩)
  simp_rw [ht]
  rw [sum_const, card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul,
    inv_mul_cancel_left₀ (by exact_mod_cast (Nat.factorial_pos k).ne')]

end QXY
