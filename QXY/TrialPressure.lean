module

public import QXY.ClassicalEnergy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! An absolute lower bound for the partition function at every spin. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Rough

open Matrix NormedSpace QXY.Ray
open scoped Matrix.Norms.Operator

variable {D : Type} [Fintype D] [DecidableEq D] {A P : Matrix D D ℝ} {r : ℝ}

theorem projected_trace (hA : A.IsSymm) (hP : P.IsSymm) (he : P*P = P) :
    (exp A * P).trace ≤ (exp A).trace := by
  let H := exp ((1/2:ℝ) • A)
  have hh : Hᵀ = H := by
    unfold H
    rw [← Matrix.exp_transpose,transpose_smul,hA.eq]
  have hg : H*H = exp A := exp_half _
  have hp : (1-P)*(1-P)=1-P := by rw [sub_mul,one_mul,mul_sub,mul_one,he,sub_self,sub_zero]
  have h : 0 ≤ (H*(1-P)*(H*(1-P))ᵀ).trace := by
    simpa only [mul_zero,zero_mul,trace_zero,add_zero] using Board.schwarz (H*(1-P)) (0 : Matrix D D ℝ)
  rw [transpose_mul,transpose_sub,transpose_one,hP.eq,hh,← Matrix.mul_assoc,
    Matrix.mul_assoc H,hp,trace_mul_cycle,hg,mul_sub,mul_one,trace_sub] at h
  exact sub_nonneg.mp h

theorem projected_lower (hA : A.IsSymm) (hP : P.IsSymm) (he : P*P = P) (ht : P.trace = 1)
    (h : r ≤ (A*P).trace) : Real.exp r ≤ (exp A).trace := by
  have hc : 0 ≤ ((A - r • (1 : Matrix D D ℝ))*P).trace := by
    rw [sub_mul,Matrix.smul_mul,one_mul,trace_sub,trace_smul,smul_eq_mul,ht,mul_one]
    exact sub_nonneg.mpr h
  have hh := increasing_line (hA.sub (Matrix.isSymm_one.smul r)) hP he hc
  rw [ht,sub_eq_add_neg,← neg_smul,
    Matrix.exp_add_of_commute _ _ ((Commute.one_right A).smul_right _),exp_scalar_id,
    Matrix.mul_smul,mul_one,Matrix.smul_mul,trace_smul,smul_eq_mul,Real.exp_neg,
    le_inv_mul_iff₀ (Real.exp_pos _),mul_one] at hh
  exact hh.trans (projected_trace hA hP he)


theorem coherent_pressure (m n : ℕ) (c : ℝ) :
    Real.exp (4*spin m^2*c*vol n) ≤ part m n c := by
  refine projected_lower (gen_symm m (fun _ => rfl)) (product_sym m n)
    (product_idem ..) (product_trace ..) ?_
  rw [kinetic_eq,Matrix.smul_mul,trace_smul,smul_eq_mul,Finset.sum_mul,trace_sum]
  simp only [product_hop,sum_const,card_univ,nsmul_eq_mul,arc_count]
  exact le_of_eq (by ring)

end QXY.Rough
