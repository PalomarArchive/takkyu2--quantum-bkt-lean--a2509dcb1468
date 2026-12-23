module

public import QXY.Pressure
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A finite-matrix variational lower bound proved by differentiating along a line. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Ray

open Matrix NormedSpace
open scoped Matrix.Norms.Operator

variable {D : Type} [Fintype D] [DecidableEq D] {A P : Matrix D D ℝ} {r : ℝ}

theorem tilted_deriv (A P : Matrix D D ℝ) (x : ℝ) :
    HasDerivAt (fun y : ℝ => (exp (y • A) * P).trace)
      (exp (x • A) * (A*P)).trace x := by
  rw [← Matrix.mul_assoc]
  exact (traceLinearMap D ℝ ℝ).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt x
    ((hasDerivAt_exp_smul_const A x).mul_const P)

theorem convex_line (hA : A.IsSymm) (hP : P.IsSymm) (he : P*P = P) (x : ℝ) :
    0 ≤ (exp (x • A) * (A * (A*P))).trace := by
  let H := exp ((1/2:ℝ) • x • A)
  have hh : Hᵀ = H := by
    unfold H
    rw [← Matrix.exp_transpose,transpose_smul,transpose_smul,hA.eq]
  have hg : H*H = exp (x • A) := exp_half _
  have hc : A * exp (x • A) = exp (x • A) * A :=
    (hasDerivAt_exp_smul_const' A x).unique (hasDerivAt_exp_smul_const A x)
  have ht : 0 ≤ (P*A*H * (P*A*H)ᵀ).trace := by
    simpa using Board.schwarz (P*A*H) (0 : Matrix D D ℝ)
  rw [transpose_mul,transpose_mul,hh,hA.eq,hP.eq,← Matrix.mul_assoc,Matrix.mul_assoc (P*A),
    hg,← Matrix.mul_assoc,trace_mul_cycle,Matrix.mul_assoc P A, hc] at ht
  simp only [← Matrix.mul_assoc,he] at ht ⊢
  rw [trace_mul_comm]
  simpa only [← Matrix.mul_assoc] using ht

theorem increasing_line (hA : A.IsSymm) (hP : P.IsSymm) (he : P*P = P)
    (hh : 0 ≤ (A*P).trace) : P.trace ≤ (exp A * P).trace := by
  have hg : Monotone (fun t : ℝ => (exp (t • A) * (A*P)).trace) := by
    refine monotone_of_deriv_nonneg (fun x => (tilted_deriv A (A*P) x).differentiableAt)
      (fun x => ?_)
    rw [(tilted_deriv A (A*P) x).deriv]
    exact convex_line hA hP he x
  have hf : MonotoneOn (fun t : ℝ => (exp (t • A) * P).trace) (Set.Ici 0) := by
    have hd : Differentiable ℝ (fun t : ℝ => (exp (t • A) * P).trace) :=
      fun t => (tilted_deriv A P t).differentiableAt
    refine monotoneOn_of_deriv_nonneg (convex_Ici _) hd.continuous.continuousOn
      hd.differentiableOn fun x hx => ?_
    rw [(tilted_deriv A P x).deriv]
    exact le_trans (by simpa using hh) (hg (show 0 ≤ x from interior_subset hx))
  simpa using hf Set.self_mem_Ici (Set.mem_Ici.mpr zero_le_one) zero_le_one

theorem exp_scalar_id (D : Type) [Fintype D] [DecidableEq D] (r : ℝ) :
    exp (r • (1 : Matrix D D ℝ)) = Real.exp r • (1 : Matrix D D ℝ) := by
  have h : Continuous (algebraMap ℝ (Matrix D D ℝ)) := by
    simp only [show (⇑(algebraMap ℝ (Matrix D D ℝ))) =
      fun t : ℝ => t • (1 : Matrix D D ℝ) from funext Algebra.algebraMap_eq_smul_one]
    fun_prop
  have he := map_exp (algebraMap ℝ (Matrix D D ℝ)) h r
  rw [Algebra.algebraMap_eq_smul_one,Algebra.algebraMap_eq_smul_one] at he
  rw [Real.exp_eq_exp_ℝ]
  exact he.symm

theorem variational (hA : A.IsSymm) (hP : P.IsSymm) (he : P*P = P) (ht : P.trace = 1)
    (hb : Bound P 1) (h : r ≤ (A*P).trace) : Real.exp r ≤ (exp A).trace := by
  have hc : 0 ≤ ((A - r • (1 : Matrix D D ℝ))*P).trace := by
    rw [sub_mul,Matrix.smul_mul,one_mul,trace_sub,trace_smul,smul_eq_mul,ht,mul_one]
    exact sub_nonneg.mpr h
  have hh := increasing_line (hA.sub (Matrix.isSymm_one.smul r)) hP he hc
  rw [ht,sub_eq_add_neg,← neg_smul,
    Matrix.exp_add_of_commute _ _ ((Commute.one_right A).smul_right _),exp_scalar_id,
    Matrix.mul_smul,mul_one,Matrix.smul_mul,trace_smul,smul_eq_mul,Real.exp_neg,
    le_inv_mul_iff₀ (Real.exp_pos _),mul_one] at hh
  exact hh.trans ((symmetric_insertion hb hA).trans_eq (one_mul _))

end QXY.Ray
