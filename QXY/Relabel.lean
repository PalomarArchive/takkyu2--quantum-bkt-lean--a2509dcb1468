module

public import QXY.BellSigns

/-! Relabelling sites, pairing configurations, and factoring the two independent replicas. -/

@[expose] public section
noncomputable section

open Classical Matrix Finset NormedSpace
open scoped Matrix.Norms.Operator Kronecker

namespace QXY

variable {X Y D : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  [Fintype D] [DecidableEq D] {K : Type} [RCLike K]

abbrev renameMat (e : X ≃ Y) := reindexAlgEquiv K K e

theorem rename_apply (e : X ≃ Y) (A : Mat X K) (x y : X) :
    renameMat e A (e x) (e y) = A x y := by
  simp [renameMat,coe_reindexAlgEquiv]

theorem rename_ext (e : X ≃ Y) {A : Mat X K} {B : Mat Y K}
    (h : ∀ x y, A x y = B (e x) (e y)) : renameMat e A = B := by
  ext x y
  obtain ⟨i,rfl⟩ := e.surjective x
  obtain ⟨j,rfl⟩ := e.surjective y
  rw [rename_apply, h]

theorem rename_trace (e : X ≃ Y) (A : Mat X K) :
    (renameMat e A).trace = A.trace := by
  exact (Fintype.sum_equiv e _ _ (fun x => (rename_apply e A x x).symm)).symm

theorem rename_exp (e : X ≃ Y) (A : Mat X K) :
    renameMat e (exp A) = exp (renameMat e A) :=
  map_exp (renameMat (K := K) e) ((renameMat (K := K) e).toLinearEquiv.toLinearMap.continuous_of_finiteDimensional) _

theorem rename_partition (e : X ≃ Y) {A : Mat X K} {B : Mat Y K}
    (h : renameMat e A = B) : (exp A).trace = (exp B).trace := by
  rw [← rename_trace e, rename_exp, h]

def renameSites (D : Type) (e : X ≃ Y) : (X → D) ≃ (Y → D) := e.arrowCongr (Equiv.refl _)

theorem rename_tensor (e : X ≃ Y) {A : X → Mat D K} {B : Y → Mat D K}
    (h : ∀ x, A x = B (e x)) :
    renameMat (renameSites D e) (tensor A) = tensor B := by
  apply rename_ext
  intro σ τ
  apply Fintype.prod_equiv e
  intro x
  simp [renameSites,h]

theorem rename_slot (e : X ≃ Y) (x : X) (A : Mat D K) :
    renameMat (renameSites D e) (atSlot x A) = atSlot (e x) A := by
  apply rename_tensor
  intro y
  simp [here]

def pairSites (X D : Type) : ((X → D) × (X → D)) ≃ (X → D × D) where
  toFun p x := (p.1 x,p.2 x)
  invFun σ := (fun x => (σ x).1, fun x => (σ x).2)
  left_inv _ := rfl
  right_inv _ := rfl

theorem rename_kron (A B : X → Mat D K) :
    renameMat (pairSites X D) (tensor A ⊗ₖ tensor B) =
      tensor (fun x => A x ⊗ₖ B x) := by
  apply rename_ext
  rintro ⟨σ,τ⟩ ⟨u,v⟩
  rw [kronecker_apply]
  simp only [tensor,Matrix.of_apply,kroneckerMap_apply,pairSites,Equiv.coe_fn_mk,
    prod_mul_distrib]

def duplicated (b : Bool) : Mat (X → D) K →ₐ[K] Mat (X → D × D) K :=
  (renameMat (pairSites X D)).toAlgHom.comp (replica b)

theorem dup_slot (b : Bool) (x : X) (A : Mat D K) :
    duplicated b (atSlot x A) = atSlot x (replica b A) := by
  change renameMat (pairSites X D) (replica b (tensor (here x A))) = tensor (here x (replica b A))
  cases b
  · rw [replica_zero, ← tensor_one, rename_kron]
    congr 1
    funext y
    by_cases h : y = x <;> simp [here,h,replica_zero]
  · rw [replica_one, ← tensor_one, rename_kron]
    congr 1
    funext y
    by_cases h : y = x <;> simp [here,h,replica_one]

theorem dup_exp (b : Bool) (A : Mat (X → D) K) :
    duplicated b (exp A) = exp (duplicated b A) :=
  map_exp (duplicated b) ((duplicated (D := D) (X := X) (K := K) b).toLinearMap.continuous_of_finiteDimensional) _

theorem dup_def (b : Bool) (A : Mat (X → D) K) :
    duplicated b A = renameMat (pairSites X D) (replica b A) := rfl

theorem dup_comm (A B : Mat (X → D) K) :
    duplicated false A * duplicated true B = duplicated true B * duplicated false A := by
  simp only [dup_def]
  rw [← map_mul,← map_mul,replica_comm]

theorem dup_trace (A B : Mat (X → D) K) :
    (duplicated false A * duplicated true B).trace = A.trace * B.trace := by
  simp only [dup_def]
  rw [← map_mul,rename_trace,replica_zero,replica_one,← mul_kronecker_mul,one_mul,mul_one,
    trace_kronecker]

theorem dup_partition (A B : Mat (X → D) K) :
    (exp (duplicated false A + duplicated true B)).trace = (exp A).trace * (exp B).trace := by
  rw [Matrix.exp_add_of_commute _ _ (dup_comm A B), ← dup_exp, ← dup_exp, dup_trace]

end QXY
