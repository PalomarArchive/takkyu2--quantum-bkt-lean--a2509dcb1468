module

public import QXY.FluxTrace
import Mathlib.Tactic.Linarith

/-! Diagonal Cauchy bounds and flow blocks, without sign assumptions on eigenvalues. -/

@[expose] public section
noncomputable section

open Classical Matrix Finset

namespace QXY

variable {D : Type} [Fintype D] [DecidableEq D] {A : Mat D ℂ} {N : ℕ}

theorem diag_square (h : A.IsHermitian) (i : D) :
    ((A^2) i i).re = ∑ j, ‖A i j‖ ^ 2 := by
  rw [sq,Matrix.mul_apply,Complex.re_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [← h.apply j i, Complex.star_def,Complex.mul_conj']
  exact (congrArg Complex.re (Complex.ofReal_pow ‖A i j‖ 2).symm)

theorem diag_even_nn (h : A.IsHermitian) (hn : Even N) (i : D) : 0 ≤ ((A^N) i i).re := by
  obtain ⟨n,rfl⟩ := hn
  rw [pow_add,← sq,diag_square (h.pow n)]
  exact sum_nonneg fun _ _ => sq_nonneg _

theorem diag_even_bound (h : A.IsHermitian) (hn : Even N) (i j : D) :
    ‖(A^N) i j‖ ^ 2 ≤ ((A^N) i i).re * ((A^N) j j).re := by
  obtain ⟨n,rfl⟩ := hn
  rw [pow_add,← sq,diag_square (h.pow n),diag_square (h.pow n),sq (A^n),Matrix.mul_apply]
  refine le_trans ?_ (sum_mul_sq_le_sq_mul_sq univ (fun t => ‖(A^n) i t‖)
    (fun t => ‖(A^n) j t‖))
  refine pow_le_pow_left₀ (norm_nonneg _) ((norm_sum_le _ _).trans ?_) _
  refine sum_le_sum fun t _ => le_of_eq ?_
  rw [← (h.pow n).apply t j, norm_mul,norm_star]

theorem Carries.pow {f : D → ℤ} (h : Carries f A 0) (n : ℕ) : Carries f (A^n) 0 := by
  induction n with
  | zero => rw [pow_zero]; exact Carries.one f
  | succ n ih => rw [pow_succ]; simpa only [add_zero] using ih.mul h

variable {p k : ℕ}

theorem tm_flow_pow (m : ℕ) {c v : ℝ} {i j : Record p k}
    (he : (TM m p k c v ^ N) i j ≠ 0) : flow j = flow i := by
  have h : Carries flow (TM m p k c v) 0 :=
    fun _ _ hg => sub_eq_zero.mpr (tm_flow m hg).symm
  exact (sub_eq_zero.mp (h.pow N i j he)).symm

theorem fluxWeight_nn (hn : Even N) (m : ℕ) (c : ℝ) (i : Record p k) :
    0 ≤ fluxWeight m p k c N i := diag_even_nn (tm_star m p k c 0) hn i

@[simp] theorem fluxWeight_inverse (m N : ℕ) (c : ℝ) (i : Record p k) :
    fluxWeight m p k c N (inverseRecord p k i) = fluxWeight m p k c N i := by
  rw [fluxWeight, fluxWeight, (tm_reflect m p k c 0).pow N i i, Complex.conj_re]

end QXY
