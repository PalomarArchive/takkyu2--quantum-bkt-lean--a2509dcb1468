module

public import QXY.SpinWord
public import QXY.Margins
public import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Tactic.Ring

/-! The two commuting factors in a pair of replicas. -/

@[expose] public section
noncomputable section

open Classical Matrix
open scoped Kronecker

namespace QXY

variable {D K : Type} [Fintype D] [DecidableEq D] [Field K]

def replica (b : Bool) : Mat D K →ₐ[K] Mat (D × D) K where
  toFun A := if b then (1 : Mat D K) ⊗ₖ A else A ⊗ₖ (1 : Mat D K)
  map_zero' := by simp
  map_one' := by simp
  map_add' A B := by cases b <;> simp [add_kronecker, kronecker_add]
  map_mul' A B := by cases b <;> simp [← mul_kronecker_mul]
  commutes' c := by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
    cases b <;> simp [smul_kronecker,kronecker_smul]

theorem replica_zero (A : Mat D K) :
    replica false A = A ⊗ₖ (1 : Mat D K) := rfl

theorem replica_one (A : Mat D K) :
    replica true A = (1 : Mat D K) ⊗ₖ A := rfl

theorem replica_comm (A B : Mat D K) :
    replica false A * replica true B = replica true B * replica false A := by
  rw [replica_zero,replica_one, ← mul_kronecker_mul, ← mul_kronecker_mul,one_mul,mul_one,
    one_mul,mul_one]

theorem replica_diagonal (b : Bool) (f : D → K) :
    replica b (diagonal f) = diagonal (fun p => f (if b then p.2 else p.1)) := by
  have he : (1 : Mat D K) = diagonal (fun _ => 1) := rfl
  cases b
  · rw [replica_zero,he,diagonal_kronecker_diagonal]; simp
  · rw [replica_one,he,diagonal_kronecker_diagonal]; simp

structure SingleAction (T : Gen → Mat D ℂ) : Prop where
  ud : T .up * T .down - T .down * T .up = T .z
  zu : T .z * T .up - T .up * T .z = (2:ℂ) • T .up
  zd : T .z * T .down - T .down * T .z = (-2:ℂ) • T .down

def replicated (T : Gen → Mat D ℂ) (a : Letter) := replica a.1 (T a.2)

theorem SingleAction.replicated {T : Gen → Mat D ℂ} (h : SingleAction T) :
    SpinAction (QXY.replicated T) := by
  rintro ⟨i,x⟩ ⟨j,y⟩
  by_cases e : i = j
  · subst j
    have hu := congrArg Neg.neg h.ud
    have hz := congrArg Neg.neg h.zu
    have ht := congrArg Neg.neg h.zd
    rw [neg_sub] at hu hz ht
    cases x <;> cases y <;>
      simp [QXY.replicated,bracket,coefficient,axisZ,coeffGen,spinCharge,
        ← map_mul,← map_sub,h.ud,h.zu,h.zd,hu,hz,ht]
  cases i <;> cases j <;> simp_all [QXY.replicated,coefficient,replica_comm]

def atom : Gen → Mat Bool ℂ
  | .up => Matrix.of fun x y => if x = true ∧ y = false then 1 else 0
  | .down => Matrix.of fun x y => if x = false ∧ y = true then 1 else 0
  | .z => diagonal fun x => if x then 1 else -1

theorem atom_action : SingleAction atom := by
  constructor <;> ext a b <;> cases a <;> cases b <;>
    norm_num [atom,Matrix.mul_apply,Fintype.sum_bool,diagonal_apply]

def fundamental := replicated atom

theorem fundamental_action : SpinAction fundamental := atom_action.replicated

theorem fundamental_z (b : Bool) : fundamental (b,.z) = diagonal (wtColor b) := by
  rw [fundamental, replicated, atom, replica_diagonal]; rfl

end QXY
