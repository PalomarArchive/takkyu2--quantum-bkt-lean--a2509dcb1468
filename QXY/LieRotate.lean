module

public import QXY.PhaseGauge
import Mathlib.Tactic.Module
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Analysis.SpecialFunctions.Exponential

/-! Quarter rotation about the first spin axis, via the two adjoint eigenoperators. -/

@[expose] public section
noncomputable section

open Classical Matrix NormedSpace
open scoped Matrix.Norms.Operator

namespace QXY

variable {D : Type} [Fintype D] [DecidableEq D]

theorem exp_scalar_c (z : ℂ) : exp (z • (1 : Mat D ℂ)) = Complex.exp z • (1 : Mat D ℂ) := by
  have h := map_exp (algebraMap ℂ (Mat D ℂ)) (continuous_algebraMap ℂ _) z
  simpa only [Algebra.algebraMap_eq_smul_one,Complex.exp_eq_exp_ℂ] using! h.symm

theorem exp_scalar_r (z : ℝ) : exp (z • (1 : Mat D ℝ)) = Real.exp z • (1 : Mat D ℝ) := by
  have h := map_exp (algebraMap ℝ (Mat D ℝ)) (continuous_algebraMap ℝ _) z
  simpa only [Algebra.algebraMap_eq_smul_one,Real.exp_eq_exp_ℝ] using! h.symm

theorem adjoint_exp {A B : Mat D ℂ} {r : ℂ} (h : A*B - B*A = r • B) (z : ℂ) :
    exp (z • A) * B = Complex.exp (z*r) • (B * exp (z • A)) := by
  have he : B * (z • A + (z*r) • (1:Mat D ℂ)) = z • A * B := by
    rw [mul_add,Matrix.mul_smul,Matrix.mul_smul,mul_one,Matrix.smul_mul,← smul_smul,← h,
      smul_sub,add_sub_cancel]
  have hx := exp_pass he
  rw [Matrix.exp_add_of_commute _ _ (((Commute.one_right _).smul_left _).smul_right _),
    exp_scalar_c,Matrix.mul_smul,mul_one,Matrix.mul_smul] at hx
  exact hx.symm

def rotArg : ℂ := Real.pi / 4 * Complex.I

theorem rotation_fixed (A : Mat D ℂ) : exp (rotArg • A) * A = A * exp (rotArg • A) :=
  (exp_pass (by rw [Matrix.smul_mul,Matrix.mul_smul] :
    A * (rotArg • A) = (rotArg • A) * A)).symm

theorem rotation_moves {A R Z : Mat D ℂ} (hr : A*R - R*A = (-2:ℂ) • Z)
    (hz : A*Z - Z*A = (-2:ℂ) • R) :
    exp (rotArg • A) * R = (-Complex.I) • Z * exp (rotArg • A) := by
  have h₁ : A*(R+Z) - (R+Z)*A = (-2:ℂ) • (R+Z) := by
    rw [mul_add,add_mul,smul_add]
    linear_combination (norm := module) hr + hz
  have h₂ : A*(R-Z) - (R-Z)*A = (2:ℂ) • (R-Z) := by
    rw [mul_sub,sub_mul,smul_sub]
    linear_combination (norm := module) hr - hz
  have hx := adjoint_exp h₁ rotArg
  have hy := adjoint_exp h₂ rotArg
  rw [show rotArg * -2 = -(Real.pi:ℂ)/2 * Complex.I by unfold rotArg; ring,
    Complex.exp_neg_pi_div_two_mul_I,mul_add,add_mul,smul_add] at hx
  rw [show rotArg * 2 = (Real.pi:ℂ)/2 * Complex.I by unfold rotArg; ring,
    Complex.exp_pi_div_two_mul_I,mul_sub,sub_mul,smul_sub] at hy
  rw [Matrix.smul_mul]
  linear_combination (norm := module) (1/2:ℂ) • hx + (1/2:ℂ) • hy

theorem rotation_local (m : ℕ) :
    let A := spinOp m .up + spinOp m .down
    let R := spinOp m .up - spinOp m .down
    exp (rotArg • A) * R = (-Complex.I) • spinOp m .z * exp (rotArg • A) := by
  intro A R
  have h := spin_action m
  apply rotation_moves
  · unfold A R
    simp only [mul_sub,sub_mul,mul_add,add_mul]
    linear_combination (norm := module) (-2:ℂ) • h.ud
  · unfold A R
    rw [mul_add,add_mul,smul_sub]
    linear_combination (norm := module) -h.zu - h.zd

end QXY
