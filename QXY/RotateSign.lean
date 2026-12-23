module

public import QXY.GlobalRotation
import Mathlib.Tactic.Linarith

/-! In the rotated basis the generator is Metzler and the middle square
is diagonal. This gives the sign needed to join two correlations. -/

@[expose] public section
noncomputable section

open Classical Matrix Finset NormedSpace

namespace QXY

variable {m n : ℕ} {c d : ℝ}

theorem metzler_heat {I : Type} [Fintype I] [DecidableEq I] {A : Mat I ℝ}
    (h : ∀ i j, i ≠ j → 0 ≤ A i j) : PositiveEntries (exp A) := by
  obtain ⟨r,hr⟩ := (Set.finite_range (fun i => -A i i)).bddAbove
  have hp : PositiveEntries (A + r • (1:Mat I ℝ)) := by
    intro i j
    rw [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply]
    by_cases he : i = j
    · subst j
      rw [ite_eq_left rfl,mul_one]
      linarith only [show -A i i ≤ r from hr (Set.mem_range_self i)]
    rw [ite_eq_right he,mul_zero,add_zero]
    exact h i j he
  have he := hp.heat
  rw [Matrix.exp_add_of_commute _ _ ((Commute.one_right _).smul_right _),
    exp_scalar_r,Matrix.mul_smul,mul_one] at he
  intro i j
  exact nonneg_of_mul_nonneg_right (he i j) (Real.exp_pos _)

theorem rotated_heat (hc : 0 ≤ c) (m n : ℕ) : PositiveEntries (exp (rotatedK m n c)) := by
  apply metzler_heat
  intro i j h
  rw [rotatedK,Matrix.smul_apply,smul_eq_mul,Matrix.sum_apply]
  refine mul_nonneg hc (sum_nonneg fun e _ => ?_)
  rw [rotatedBond,Matrix.smul_apply,smul_eq_mul,Matrix.add_apply,sz,sz,diagonal_mul_diagonal,
    diagonal_apply_ne _ h,add_zero]
  exact mul_nonneg (by norm_num) (((sx_nn m _).mul (sx_nn m _)) i j)

theorem sz_sq_nn (m : ℕ) (x : Site n) : PositiveEntries (sz m x * sz m x) := by
  intro i j
  rw [sz,diagonal_mul_diagonal,diagonal_apply]
  split
  · exact mul_self_nonneg _
  · exact le_rfl

theorem skew_square_sign (hc : 0 ≤ c) (hd : 0 ≤ d) (m : ℕ) (x y z : Site n) :
    timeTrace c d (sx m x * sx m z) (sr m y * sr m y) ≤ 0 := by
  have h := ((((turns_evol m n c).mul ((turns_x m x).mul (turns_x m z))).mul
    (turns_evol m n d)).mul (turns_rr m y y)).trace
  rw [timeTrace,fourTrace,h,mul_neg,trace_neg,neg_nonpos]
  exact ((((rotated_heat hc m n).mul ((sx_nn m _).mul (sx_nn m _))).mul
    (rotated_heat hd m n)).mul (sz_sq_nn m y)).trace

end QXY
