module

public import QXY.Slots
public import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic.Ring

/-! Normalized insertion of the symmetric projector, cyclicity and changes of basis. -/

@[expose] public section
noncomputable section

open Classical Matrix Finset Equiv

namespace QXY

variable {D K : Type} [Fintype D] [DecidableEq D] [Field K] {k : ℕ}

def symTr (k : ℕ) : Mat (Multi k D) K →ₗ[K] K where
  toFun M := (k.factorial : K)⁻¹ * ∑ p : Perm (Fin k), ∑ x, M x (x ∘ p)
  map_add' M N := by simp [Matrix.add_apply,sum_add_distrib,mul_add]
  map_smul' c M := by simp [Matrix.smul_apply, ← Finset.mul_sum,mul_left_comm]

omit [DecidableEq D] in
theorem symTr_apply (M : Mat (Multi k D) K) :
    symTr k M = (k.factorial : K)⁻¹ * ∑ p : Perm (Fin k), ∑ x, M x (x ∘ p) := rfl

def slotInv (M : Mat (Multi k D) K) : Prop :=
  ∀ (p : Perm (Fin k)) (x y : Multi k D), M (x ∘ p) (y ∘ p) = M x y

def shuffle (D : Type) (p : Perm (Fin k)) : Perm (Multi k D) :=
  p.symm.arrowCongr (Equiv.refl _)

omit [Fintype D] [DecidableEq D] in
theorem shuffle_apply (p : Perm (Fin k)) (x : Multi k D) : shuffle D p x = x ∘ p := rfl

omit [DecidableEq D] in
theorem symTr_cyclic {A : Mat (Multi k D) K} (h : slotInv A) (B : Mat (Multi k D) K) :
    symTr k (A*B) = symTr k (B*A) := by
  rw [symTr_apply, symTr_apply]
  congr 1
  refine sum_congr rfl fun p _ => ?_
  simp only [Matrix.mul_apply]
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  refine Fintype.sum_equiv (shuffle D p) _ _ (fun x => ?_)
  rw [shuffle_apply, h, mul_comm]

theorem act_inv (k : ℕ) (A : Mat D K) : slotInv (act k A) := by
  intro p x y
  rw [act, Matrix.sum_apply, Matrix.sum_apply]
  refine Fintype.sum_equiv p _ _ fun i => ?_
  rw [slot_apply, slot_apply]
  have he : (∀ j, j ≠ i → (x ∘ p) j = (y ∘ p) j) ↔
      ∀ z, z ≠ p i → x z = y z := by
    constructor
    · intro h z hz
      obtain ⟨j,rfl⟩ := p.surjective z
      exact h j (fun e => hz (congrArg p e))
    · exact fun h j hj => h (p j) (p.injective.ne hj)
  split <;> split <;> first | rfl | tauto

omit [DecidableEq D] [Fintype D] in
theorem diagonalTensor_inv (k : ℕ) (A : Mat D K) : slotInv (diagonalTensor k A) := by
  intro p x y
  exact Equiv.prod_comp p (fun j => A (x j) (y j))

def acted {L : Type} (k : ℕ) (F : L → Mat D K) (w : List L) :=
  (w.map fun l => act k (F l)).prod

theorem acted_intertwine {L : Type} {F G : L → Mat D K} {U : Mat D K}
    (h : ∀ l, U*F l = G l*U) (k : ℕ) (w : List L) :
    diagonalTensor k U * acted k F w = acted k G w * diagonalTensor k U := by
  induction w with
  | nil => simp [acted]
  | cons l w ih =>
    change _ * (act k (F l) * acted k F w) = act k (G l) * acted k G w * _
    rw [← mul_assoc, act_intertwine (h l), mul_assoc, ih, mul_assoc]

theorem symTr_change {L : Type} {F G : L → Mat D K} {U V : Mat D K}
    (h₁ : U*V = 1) (h₂ : V*U = 1) (h : ∀ l, U*F l = G l*U) (k : ℕ) (w : List L) :
    symTr k (acted k F w) = symTr k (acted k G w) := by
  have he := symTr_cyclic (diagonalTensor_inv k U) (acted k F w * diagonalTensor k V)
  rw [← mul_assoc, acted_intertwine h, mul_assoc, diagonalTensor_mul, h₁, diagonalTensor_one,
    mul_one, mul_assoc, diagonalTensor_mul, h₂, diagonalTensor_one, mul_one] at he
  exact he.symm

end QXY
