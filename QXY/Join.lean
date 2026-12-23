module

public import QXY.RotateSign
import Mathlib.Tactic.Linarith

/-! Joining at one spacetime point by a change of spin axes.
The two outer points are at the same time, as needed for spatial propagation. -/

@[expose] public section
noncomputable section

open Classical Matrix Finset NormedSpace

namespace QXY

variable {m n : ℕ} {c d : ℝ}

@[simp] theorem evol_zero (m n : ℕ) : evol m n 0 = 1 := by
  rw [evol,kinetic_eq,zero_smul,exp_zero]

theorem evol_symm (m n : ℕ) (c : ℝ) : (evol m n c)ᵀ = evol m n c := by
  rw [evol,← Matrix.exp_transpose,kinetic_eq,transpose_smul,transpose_sum]
  simp only [hop_transpose,sum_rev]

theorem sx_symm (m : ℕ) (x : Site n) : (sx m x)ᵀ = sx m x := by
  rw [sx,lower,transpose_add,transpose_transpose,add_comm]

theorem corr_symm (m : ℕ) (c d : ℝ) (x y : Site n) :
    corr m c d x y = corr m c d y x := by
  rw [corr,corr,timeTrace,timeTrace,fourTrace,fourTrace]
  refine congrArg (· / part m n (c+d)) ?_
  conv_lhs =>
    rw [← trace_transpose,transpose_mul,transpose_mul,transpose_mul,
      sx_symm,sx_symm,evol_symm,evol_symm]
    simp only [← Matrix.mul_assoc]
    rw [trace_mul_cycle]
  simp only [Matrix.mul_assoc]

def equalCorr (m : ℕ) (c : ℝ) (x y : Site n) := corr m c 0 x y

theorem equal_part (m : ℕ) (c : ℝ) (x y : Site n) :
    equalCorr m c x y * part m n c = (evol m n c * (sx m x * sx m y)).trace := by
  simpa only [equalCorr,add_zero,timeTrace,fourTrace,evol_zero,mul_one,Matrix.mul_assoc]
    using! corr_part m c 0 x y

theorem equal_nn (hc : 0 ≤ c) (m : ℕ) (x y : Site n) :
    0 ≤ equalCorr m c x y := corr_nn hc le_rfl m x y

theorem transverse_trace (hc : 0 ≤ c) (hd : 0 ≤ d) (m : ℕ) (x y z : Site n) :
    timeTrace c d (sx m x * sx m z) (sx m y * sx m y) ≤
      (4 * cap m^2) * (evol m n (c+d) * (sx m x * sx m z)).trace := by
  have hs := skew_square_sign hc hd m x y z
  refine le_trans (le_sub_iff_add_le.mpr (add_le_of_nonpos_right hs)) ?_
  rw [← time_sub_right,transverse_eq,timeTrace,fourTrace,add_comm c d,← evol_mul,
    ← trace_mul_cycle (evol m n c) (sx m x * sx m z) (evol m n d)]
  simp only [trace,diag_apply,mul_diagonal,Finset.mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (transverse_le ..)
    ((((evol_nn hc m n).mul ((sx_nn m x).mul (sx_nn m z))).mul (evol_nn hd m n)) i i)

theorem join_time (hc : 0 ≤ c) (hd : 0 ≤ d) (m : ℕ) (x y z : Site n) :
    corr m c d x y * corr m c d z y ≤ (4 * cap m^2) * equalCorr m (c+d) x z := by
  have hg : timeTrace c d (sx m x) (sx m y) * timeTrace c d (sx m z) (sx m y) ≤
      timeTrace c d (sx m x * sx m z) (sx m y * sx m y) * part m n (c+d) :=
    ginibre hc hd m x z y y false false
  have hp := part_pos m n (c+d)
  have h := hg.trans (mul_le_mul_of_nonneg_right (transverse_trace hc hd m x y z) hp.le)
  rw [← corr_part,← corr_part,← equal_part] at h
  apply le_of_mul_le_mul_right _ (pow_pos hp 2)
  linarith only [h]

theorem join_equal (hc : 0 ≤ c) (m : ℕ) (x y z : Site n) :
    equalCorr m c x y * equalCorr m c y z ≤ (4 * cap m^2) * equalCorr m c x z := by
  have h := join_time hc le_rfl m x y z
  rw [add_zero,corr_symm m c 0 z] at h
  exact h

end QXY
