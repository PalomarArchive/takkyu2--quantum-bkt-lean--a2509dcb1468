module

public import QXY.Tensor
import Mathlib.Tactic.Ring

/-! Diagonal action on tensor factors. The same site calculus applies on arbitrary finite graphs. -/

@[expose] public section
noncomputable section

open Classical Matrix Finset

namespace QXY

abbrev Mat (D K : Type) := Matrix D D K
abbrev Multi (k : ℕ) (D : Type) := Fin k → D

variable {X D K : Type} [Fintype X] [DecidableEq X] [Fintype D] [DecidableEq D]
variable [Field K] {k : ℕ}

def atSlot (x : X) : Mat D K →ₐ[K] Mat (X → D) K where
  toFun A := tensor (here x A)
  map_zero' := by
    ext σ τ
    simp [tensor_here]
  map_one' := by
    simp [show here x (1 : Mat D K) = fun _ => 1 by funext; simp [here], tensor_one]
  map_add' A B := by
    ext σ τ
    simp only [Matrix.add_apply, tensor_here]
    split <;> simp
  map_mul' A B := by
    rw [tensor_mul]
    congr 1
    funext y
    by_cases h : y = x <;> simp [here,h]
  commutes' r := by
    ext σ τ
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, tensor_here,
      ← show tensor (here x (1 : Mat D K)) = 1 by
        simp [show here x (1 : Mat D K) = fun _ => 1 by funext; simp [here], tensor_one],
      Matrix.smul_apply, Matrix.smul_apply, tensor_here]
    split <;> simp

theorem slot_apply (x : X) (A : Mat D K) (σ τ : X → D) :
    atSlot x A σ τ = if ∀ y, y ≠ x → σ y = τ y then A (σ x) (τ x) else 0 :=
  tensor_here x A σ τ

theorem slot_comm {x y : X} (h : x ≠ y) (A B : Mat D K) :
    atSlot x A * atSlot y B = atSlot y B * atSlot x A := by
  change tensor (here x A) * tensor (here y B) = tensor (here y B) * tensor (here x A)
  rw [tensor_mul, tensor_mul]
  congr 1
  funext z
  by_cases e : z = x
  · subst z; simp [here,h]
  · simp [here,e]

def act (k : ℕ) (A : Mat D K) : Mat (Multi k D) K := ∑ j, atSlot j A

theorem act_add (k : ℕ) (A B : Mat D K) : act k (A+B) = act k A + act k B := by
  simp [act, sum_add_distrib]

theorem act_sub (k : ℕ) (A B : Mat D K) : act k (A-B) = act k A - act k B := by
  simp [act, sum_sub_distrib]

theorem act_smul (k : ℕ) (A : Mat D K) (c : K) : act k (c • A) = c • act k A := by
  simp [act,Finset.smul_sum]

theorem act_comm (k : ℕ) (A B : Mat D K) :
    act k A * act k B - act k B * act k A = act k (A * B - B * A) := by
  rw [act, Finset.sum_mul, Finset.mul_sum, ← sum_sub_distrib]
  conv_rhs => rw [act]
  refine sum_congr rfl fun i _ => ?_
  rw [act, Finset.sum_mul, Finset.mul_sum, ← sum_sub_distrib, sum_eq_single_of_mem i (mem_univ i)]
  · simp
  intro j _ h
  rw [slot_comm h.symm, sub_self]

def diagonalTensor (k : ℕ) (A : Mat D K) : Mat (Multi k D) K := tensor fun _ => A

omit [DecidableEq D] in
theorem diagonalTensor_mul (k : ℕ) (A B : Mat D K) :
    diagonalTensor k A * diagonalTensor k B = diagonalTensor k (A*B) :=
  tensor_mul _ _

omit [Fintype D] in
theorem diagonalTensor_one (k : ℕ) : diagonalTensor k (1 : Mat D K) = 1 := tensor_one

theorem act_intertwine {A B U : Mat D K} (h : U*A = B*U) (k : ℕ) :
    diagonalTensor k U * act k A = act k B * diagonalTensor k U := by
  rw [act, act, Finset.mul_sum, Finset.sum_mul]
  refine sum_congr rfl fun i _ => ?_
  change tensor _ * tensor (here i A) = tensor (here i B) * tensor _
  rw [tensor_mul, tensor_mul]
  congr 1
  funext j
  by_cases e : j = i <;> simp [here,e,h]

theorem act_diag (k : ℕ) (f : D → K) :
    act k (diagonal f) = diagonal (fun σ => ∑ i : Fin k, f (σ i)) := by
  ext σ τ
  rw [act, Matrix.sum_apply, diagonal_apply]
  by_cases h : σ = τ
  · subst τ
    simp [slot_apply]
  rw [ite_eq_right h]
  refine sum_eq_zero fun i _ => ?_
  rw [slot_apply, diagonal_apply]
  split
  · next e =>
    exact ite_eq_right (fun s => h (funext (fun j => by
      by_cases a : j = i
      · rw [a,s]
      exact e j a)))
  rfl

end QXY
