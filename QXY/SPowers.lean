module

public import QXY.Model
public import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Tactic.Linarith

/-! Power sums, including an absolute diagonal estimate for odd powers. -/

@[expose] public section
noncomputable section

open Classical Matrix Finset

namespace QXY

variable {D : Type} [Fintype D] [DecidableEq D] {A : Matrix D D ℂ}

theorem spectral_power (h : A.IsHermitian) (n : ℕ) :
    A ^ n = (h.eigenvectorUnitary.val * diagonal (fun i => ((h.eigenvalues i ^ n : ℝ) : ℂ)))
      * star h.eigenvectorUnitary.val := by
  conv_lhs => rw [h.spectral_theorem, ← map_pow,Unitary.conjStarAlgAut_apply,diagonal_pow]
  congr 3
  funext i
  simp only [Pi.pow_apply,Function.comp_apply,Complex.ofReal_pow]
  rfl

theorem spectral_trace (h : A.IsHermitian) (n : ℕ) :
    (A^n).trace = ((∑ i, h.eigenvalues i ^ n : ℝ) : ℂ) := by
  rw [spectral_power h,trace_mul_cycle,h.eigenvectorUnitary.property.1,one_mul,
    trace_diagonal,Complex.ofReal_sum]

theorem spectral_real (h : A.IsHermitian) (n : ℕ) :
    (A^n).trace.re = ∑ i, h.eigenvalues i ^ n := by
  rw [spectral_trace h,Complex.ofReal_re]

theorem unit_column (u : unitaryGroup D ℂ) (j : D) : ∑ i, ‖u.val i j‖^2 = 1 := by
  have he := congrArg (fun a : Matrix D D ℂ => (a j j).re) u.property.1
  simp only [Matrix.mul_apply,Complex.re_sum,Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_apply,Matrix.one_apply_eq,Complex.one_re] at he
  refine Eq.trans (sum_congr rfl fun i _ => ?_) he
  rw [mul_comm, Complex.star_def,Complex.mul_conj',← Complex.ofReal_pow,Complex.ofReal_re]

theorem spectral_diag (h : A.IsHermitian) (n : ℕ) :
    ∑ i, ‖(A^n) i i‖ ≤ ∑ j, |h.eigenvalues j| ^ n := by
  rw [spectral_power h]
  have hm (i : D) :
      ‖((h.eigenvectorUnitary.val * diagonal (fun j => ((h.eigenvalues j ^ n : ℝ) : ℂ)))
        * star h.eigenvectorUnitary.val) i i‖ ≤
        ∑ j, ‖h.eigenvectorUnitary.val i j‖^2 * |h.eigenvalues j|^n := by
    rw [Matrix.mul_apply]
    refine (norm_sum_le _ _).trans (sum_le_sum fun j _ => le_of_eq ?_)
    rw [Matrix.mul_diagonal, Matrix.star_eq_conjTranspose,Matrix.conjTranspose_apply,
      norm_mul,norm_mul,norm_star,Complex.norm_real, Real.norm_eq_abs,abs_pow]
    ring
  refine (sum_le_sum fun i _ => hm i).trans_eq ?_
  rw [sum_comm]
  simp only [← Finset.sum_mul,unit_column,one_mul]

end QXY
