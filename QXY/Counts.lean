module

public import QXY.Orbit
import Mathlib.Tactic.Ring

/-! Joint diagonal action on symmetric powers is indexed by occupation numbers. -/

@[expose] public section
noncomputable section

open Classical Finset Equiv Matrix

namespace QXY

variable {D K : Type} [Fintype D] [DecidableEq D] {k : ℕ}

def Counts (k : ℕ) (D : Type) [Fintype D] := {a : D → ℕ // ∑ d, a d = k}

def populations (x : Multi k D) : Counts k D :=
  ⟨fun d => ∑ i, if x i = d then 1 else 0, by rw [sum_comm]; simp⟩

theorem populations_eq (x : Multi k D) (d : D) :
    (populations x).val d = Fintype.card {i // x i = d} := by
  rw [Fintype.card_subtype]
  simp [populations]

theorem populations_surj : Function.Surjective (populations (k := k) (D := D)) := by
  intro a
  let e : Fin k ≃ (Σ d : D, Fin (a.val d)) :=
    Fintype.equivOfCardEq (by simp [Fintype.card_sigma, a.property])
  refine ⟨fun i => (e i).1, Subtype.ext (funext (fun d => ?_))⟩
  change (∑ i, if (e i).1 = d then 1 else 0) = a.val d
  rw [Equiv.sum_comp e (fun t => if t.1 = d then (1 : ℕ) else 0), Fintype.sum_sigma]
  rw [sum_eq_single_of_mem d (mem_univ _)]
  · simp
  intro b _ hb
  simp [hb]

instance (k : ℕ) (D : Type) [Fintype D] : Fintype (Counts k D) :=
  Fintype.ofSurjective _ populations_surj

theorem populations_orbit (x y : Multi k D) :
    populations x = populations y ↔ ∃ p : Perm (Fin k), x = y ∘ p := by
  constructor
  · intro h
    let e (d : D) : {i // x i = d} ≃ {i // y i = d} := Fintype.equivOfCardEq (by
      rw [← populations_eq, ← populations_eq, h])
    exact ⟨Equiv.ofFiberEquiv e, funext (fun i => (Equiv.ofFiberEquiv_map e i).symm)⟩
  rintro ⟨p,rfl⟩
  exact Subtype.ext (funext fun d => Equiv.sum_comp p (fun i => if y i = d then 1 else 0))

theorem weighted_population [Semiring K] (x : Multi k D) (g : D → K) :
    ∑ d, ((populations x).val d : K) * g d = ∑ i, g (x i) := by
  simp only [populations, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, Finset.sum_mul]
  rw [sum_comm]
  simp [ite_mul]

theorem symTr_counts [Field K] [CharZero K] (g : Counts k D → K) :
    symTr k (diagonal (fun x => g (populations x))) = ∑ a, g a :=
  orbit_sum populations populations_surj populations_orbit g

end QXY
