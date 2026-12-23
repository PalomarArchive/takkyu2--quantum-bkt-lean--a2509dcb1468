module

public import QXY.RealBlocks
public import QXY.HS
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Hilbert-Schmidt bounds with arbitrary unitary factors at the ends of a time interval. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Mark

open Matrix NormedSpace
open scoped Matrix.Norms.Operator ComplexConjugate

variable {D : Type} [Fintype D] [DecidableEq D]
  {A B : Matrix D D ℝ} {X Y U : Matrix D D ℂ} {z : ℂ} {r s : ℝ}

omit [DecidableEq D] in
theorem hs_times (X Y : Matrix D D ℂ) : hs (X*Y) ≤ hs X * hs Y := by
  rw [hs,hs,hs,Finset.sum_mul]
  refine sum_le_sum fun i _ => ?_
  rw [sum_comm (f := fun i j => ‖Y i j‖^2),Finset.mul_sum]
  refine sum_le_sum fun j _ => ?_
  rw [Matrix.mul_apply]
  refine le_trans ?_ (sum_mul_sq_le_sq_mul_sq univ (fun k => ‖X i k‖) (fun k => ‖Y k j‖))
  exact pow_le_pow_left₀ (norm_nonneg _) (by
    simpa only [norm_mul] using norm_sum_le univ (fun k => X i k * Y k j)) 2

def Rotation (U : Matrix D D ℂ) : Prop := U*Uᴴ = 1 ∧ Uᴴ*U = 1

theorem identity_rotation : Rotation (1 : Matrix D D ℂ) := by simp [Rotation]

theorem Rotation.mul (h : Rotation X) (k : Rotation Y) : Rotation (X*Y) := by
  constructor
  · rw [conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc Y,k.1,one_mul,h.1]
  rw [conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc Xᴴ,h.2,one_mul,k.2]

theorem Rotation.right (h : Rotation U) (X : Matrix D D ℂ) : hs (X*U) = hs X := by
  rw [hs_trace,hs_trace,conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc U,
    h.1,one_mul]

theorem Rotation.left (h : Rotation U) (X : Matrix D D ℂ) : hs (U*X) = hs X := by
  rw [← hs_star,conjTranspose_mul,(show Rotation Uᴴ by
    rw [Rotation,conjTranspose_conjTranspose]; exact ⟨h.2,h.1⟩).right,hs_star]

theorem unitary_pair (h : Rotation U) (ha : hs X ≤ r) (hb : hs Y ≤ r) :
    ‖(X*Y*U).trace‖ ≤ r := by
  rw [Matrix.mul_assoc]
  refine le_of_pow_le_pow_left₀ (n := 2) (by norm_num) ((hs_nn _).trans ha)
    ((trace_cs ..).trans ?_)
  rw [h.right,sq]
  exact mul_le_mul ha hb (hs_nn _) ((hs_nn _).trans ha)

theorem exp_rotation (h : Xᴴ = -X) : Rotation (exp X) := by
  rw [Rotation,← Matrix.exp_conjTranspose,h,← Matrix.exp_add_of_commute _ _ (Commute.refl X).neg_right,
    ← Matrix.exp_add_of_commute _ _ (Commute.refl X).neg_left,add_neg_cancel,neg_add_cancel,
    NormedSpace.exp_zero]
  exact ⟨rfl,rfl⟩

theorem hs_exponential [Nonempty D] (X : Matrix D D ℂ) :
    hs (exp X) ≤ (exp (X+Xᴴ)).trace.re := by
  have h := split_exp (realBlocks D X)
  rw [← block_exp,← block_adj,← map_mul,block_trace,← block_adj,← map_add,← block_exp,
    block_trace] at h
  rw [hs_trace]
  linarith

end QXY.Mark
