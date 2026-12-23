module

public import QXY.HeatSlope
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Comparing a filtered heat kernel with a second Hamiltonian by convexity in the two times. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Polar

open QXY.Ray QXY.Rough Matrix NormedSpace
open scoped Matrix.Norms.Operator

variable {I : Type} [Fintype I] [DecidableEq I] {A B : Matrix I I ℝ}

def bridge (A B T U : Matrix I I ℝ) (x : ℝ) :=
  (exp (x • B)*T*exp ((1-x) • A)*Uᵀ).trace

theorem bridge_deriv (A B T U : Matrix I I ℝ) (x : ℝ) :
    HasDerivAt (bridge A B T U) (bridge A B (B*T-T*A) U x) x := by
  have he : HasDerivAt (fun z : ℝ => exp ((1-z) • A)) (-(A*exp ((1-x) • A))) x := by
    have h := (hasDerivAt_exp_smul_const' A (1-x)).scomp x
      ((hasDerivAt_id' x).const_sub 1)
    rw [neg_smul,one_smul] at h
    exact h
  have hh := (traceLinearMap I ℝ ℝ).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt x
    ((((hasDerivAt_exp_smul_const B x).mul_const T).mul he).mul_const Uᵀ)
  convert hh using 1
  · rfl
  change (exp (x • B)*(B*T-T*A)*exp ((1-x) • A)*Uᵀ).trace = ((exp (x • B)*B*T*exp ((1-x) • A)+exp (x • B)*T* -(A*exp ((1-x) • A)))*Uᵀ).trace
  simp only [Matrix.mul_assoc,mul_add,mul_neg,neg_mul,sub_eq_add_neg,add_mul]

theorem bridge_symm (ha : A.IsSymm) (hb : B.IsSymm) (T U : Matrix I I ℝ) (x : ℝ) :
    bridge A B T U x = bridge A B U T x := by
  unfold bridge
  rw [← trace_transpose,transpose_mul,transpose_mul,transpose_mul,transpose_transpose,
    ← Matrix.exp_transpose,← Matrix.exp_transpose,transpose_smul,transpose_smul,ha.eq,hb.eq]
  simp only [Matrix.mul_assoc]
  rw [trace_mul_comm (exp _)]
  simp only [Matrix.mul_assoc]

theorem bridge_nn (ha : A.IsSymm) (hb : B.IsSymm) (T : Matrix I I ℝ) (x : ℝ) :
    0 ≤ bridge A B T T x := by
  let C := exp ((1/2:ℝ) • (x • B))
  let D := exp ((1/2:ℝ) • ((1-x) • A))
  have hc : Cᵀ = C := by unfold C; rw [← Matrix.exp_transpose,transpose_smul,transpose_smul,hb.eq]
  have hd : Dᵀ = D := by unfold D; rw [← Matrix.exp_transpose,transpose_smul,transpose_smul,ha.eq]
  have hk : 0 ≤ ((C*T*D)*(C*T*D)ᵀ).trace := by
    simpa using Board.schwarz (C*T*D) (0 : Matrix I I ℝ)
  have h₁ : C*C = exp (x • B) := exp_half _
  have h₂ : D*D = exp ((1-x) • A) := exp_half _
  rw [bridge,← h₁,← h₂]
  rw [transpose_mul,transpose_mul,hc,hd] at hk
  simp only [Matrix.mul_assoc] at hk ⊢
  rw [trace_mul_comm C]
  simpa only [Matrix.mul_assoc] using hk

theorem bridge_tangent (ha : A.IsSymm) (hb : B.IsSymm) (T : Matrix I I ℝ) :
    (exp A * (Tᵀ * B * T)).trace - (exp A * (Tᵀ * T * A)).trace +
      (exp A * (Tᵀ * T)).trace ≤ (exp B * (T*Tᵀ)).trace := by
  let V := B*T-T*A
  have hd : Differentiable ℝ (bridge A B T T) := fun x => (bridge_deriv ..).differentiableAt
  have hm : Monotone (bridge A B V T) := by
    rw [show bridge A B V T = bridge A B T V by funext; apply bridge_symm ha hb]
    apply monotone_of_deriv_nonneg (fun x => (bridge_deriv ..).differentiableAt)
    intro x
    rw [(bridge_deriv ..).deriv]
    exact bridge_nn ha hb V x
  obtain ⟨x,hx,he⟩ := exists_deriv_eq_slope (bridge A B T T) zero_lt_one
    hd.continuous.continuousOn hd.differentiableOn
  rw [(bridge_deriv ..).deriv,sub_zero,div_one] at he
  have h := (hm hx.1.le).trans he.le
  rw [bridge,bridge,bridge,zero_smul,exp_zero,one_mul,one_mul,sub_zero,one_smul,
    sub_self,zero_smul,exp_zero,mul_one] at h
  rw [Matrix.mul_assoc _ (exp A),trace_mul_comm V,Matrix.mul_assoc T (exp A),trace_mul_comm T,
    one_smul] at h
  unfold V at h
  rw [mul_sub,trace_sub] at h
  simpa only [Matrix.mul_assoc] using le_sub_iff_add_le.mp h

theorem compensated (ha : A.IsSymm) (hb : B.IsSymm) (T : Matrix I I ℝ) (r : ℝ) :
    (exp A * (Tᵀ * B * T)).trace - (exp A * (Tᵀ * T * A)).trace +
      (1-r)*(exp A * (Tᵀ * T)).trace ≤ Real.exp (-r)*(exp B * (T*Tᵀ)).trace := by
  have h := bridge_tangent ha (hb.add (Matrix.isSymm_one.smul (-r))) T
  rw [Matrix.exp_add_of_commute B _ ((Commute.one_right B).smul_right _),
    exp_scalar_id,Matrix.mul_smul,mul_one,Matrix.smul_mul,trace_smul,smul_eq_mul,
    mul_add,add_mul,Matrix.mul_smul,mul_one,Matrix.smul_mul,mul_add,
    Matrix.mul_smul,trace_add,trace_smul,smul_eq_mul] at h
  linarith

end QXY.Polar
