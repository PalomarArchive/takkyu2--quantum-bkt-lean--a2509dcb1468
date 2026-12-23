module

public import QXY.PressureTrial
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A lower bound on the thermal energy with an arbitrary nonnegative diagonal insertion. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Rough

open Matrix NormedSpace QXY.Ray
open scoped Matrix.Norms.Operator

variable {I : Type} [Fintype I] [DecidableEq I] {A : Matrix I I ℝ} {f : I → ℝ}
  {r t : ℝ}

theorem weighted_square (hA : A.IsSymm) (hf : ∀ i, 0 ≤ f i) (x : ℝ) :
    0 ≤ (exp (x • A) * (A * (A*diagonal f))).trace := by
  let H := exp ((1/2:ℝ) • x • A)
  have hh : Hᵀ = H := by
    unfold H
    rw [← Matrix.exp_transpose,transpose_smul,transpose_smul,hA.eq]
  have hg : H*H = exp (x • A) := exp_half _
  have hc : A * H = H * A := by
    unfold H
    rw [smul_smul]
    exact (hasDerivAt_exp_smul_const' A _).unique (hasDerivAt_exp_smul_const A _)
  have he : exp (x • A) * (A * (A*diagonal f)) = (H*A) * (H*A)ᵀ * diagonal f := by
    rw [← hg,transpose_mul,hA.eq,hh,← Matrix.mul_assoc (H*A) A,Matrix.mul_assoc (H*A) A,
      hc,← Matrix.mul_assoc (H*A),Matrix.mul_assoc H A H,hc]
    simp only [Matrix.mul_assoc]
  rw [he,trace]
  refine sum_nonneg fun i _ => ?_
  rw [diag_apply,mul_diagonal,Matrix.mul_apply]
  exact mul_nonneg (sum_nonneg fun j _ => mul_self_nonneg _) (hf i)

theorem slope_sign (hA : A.IsSymm) (hf : ∀ i, 0 ≤ f i)
    (ht : 0 < t) (h : (diagonal f).trace ≤ (exp (t • A) * diagonal f).trace) :
    0 ≤ (exp (t • A) * (A*diagonal f)).trace := by
  let G (x : ℝ) := (exp (x • A) * diagonal f).trace
  have hd : Differentiable ℝ G :=
    fun x => (tilted_deriv A (diagonal f) x).differentiableAt
  have h' : G 0 ≤ G t := by simpa [G] using h
  have hg : Monotone (fun x : ℝ => (exp (x • A) * (A*diagonal f)).trace) := by
    refine monotone_of_deriv_nonneg (fun x =>
      (tilted_deriv A (A*diagonal f) x).differentiableAt) (fun x => ?_)
    rw [(tilted_deriv A (A*diagonal f) x).deriv]
    exact weighted_square hA hf x
  obtain ⟨x,hx,he⟩ := exists_deriv_eq_slope G ht hd.continuous.continuousOn hd.differentiableOn
  have h₁ : deriv G x = (exp (x • A)*(A*diagonal f)).trace :=
    (tilted_deriv A (diagonal f) x).deriv
  rw [h₁,sub_zero] at he
  exact (le_trans (div_nonneg (sub_nonneg.mpr h') ht.le) he.symm.le).trans (hg hx.2.le)

theorem slope_energy (hA : A.IsSymm) (hf : ∀ i, 0 ≤ f i) (ht : 0 < t)
    (h : Real.exp (r*t)*(diagonal f).trace ≤ (exp (t • A) * diagonal f).trace) :
    r*(exp (t • A) * diagonal f).trace ≤ (exp (t • A) * (A*diagonal f)).trace := by
  have he : exp (t • (A-r • (1 : Matrix I I ℝ))) = Real.exp (-(r*t)) • exp (t • A) := by
    rw [smul_sub,smul_smul,sub_eq_add_neg,← neg_smul,
      Matrix.exp_add_of_commute _ _ ((Commute.one_right _).smul_right _),exp_scalar_id,
      Matrix.mul_smul,mul_one,mul_comm t]
  have hh : (diagonal f).trace ≤ (exp (t • (A-r • (1 : Matrix I I ℝ))) * diagonal f).trace := by
    rw [he,Matrix.smul_mul,trace_smul,smul_eq_mul,Real.exp_neg,
      le_inv_mul_iff₀ (Real.exp_pos _)]
    exact h
  have h₁ := slope_sign (hA.sub (Matrix.isSymm_one.smul r)) hf ht hh
  rw [he,Matrix.smul_mul,trace_smul,smul_eq_mul,sub_mul,Matrix.smul_mul,one_mul,
    mul_sub,Matrix.mul_smul,trace_sub,trace_smul,smul_eq_mul] at h₁
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right h₁ (Real.exp_pos _))

end QXY.Rough
