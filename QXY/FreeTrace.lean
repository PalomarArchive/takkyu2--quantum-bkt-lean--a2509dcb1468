module

public import QXY.Trapped
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Uncoupled Gibbs weights. A single geometric sum bounds every local ceiling. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Bose

open Matrix NormedSpace QXY.Mark

variable {m n ν : ℕ} {β : ℝ}

theorem free_diagonal (m n ν : ℕ) (β : ℝ) :
    pinning m ν (fun _ : Site n => β) univ =
      diagonal (fun σ : State m n => ∑ x, -β * (((σ x).val:ℝ)-ν)^2) := by
  ext σ τ
  rw [pinning,Matrix.sum_apply,diagonal_apply]
  by_cases h : σ = τ
  · subst τ
    simp only [Matrix.smul_apply,well,diagonal_apply_eq,smul_eq_mul,ite_true]
  simp only [Matrix.smul_apply,well,diagonal_apply_ne _ h,smul_zero,sum_const_zero,ite_eq_right h]

theorem free_trace (m n ν : ℕ) (β : ℝ) :
    (exp (pinning m ν (fun _ : Site n => β) univ)).trace =
      scalarZ m ν β ^ Fintype.card (Site n) := by
  rw [free_diagonal,diagonal_exp,trace]
  simp only [diag_apply,diagonal_apply_eq,Function.comp_apply,Real.exp_sum]
  rw [← Fintype.prod_sum (fun _ : Site n => fun j : Digit m => Real.exp (-β*((j.val:ℝ)-ν)^2))]
  simp [scalarZ]

def wall (ν : ℕ) (β : ℝ) := Real.exp (β*(ν+1:ℝ)) * (1-Real.exp (-β))⁻¹

theorem wall_pos (ν : ℕ) (hb : 0 < β) : 0 < wall ν β :=
  mul_pos (Real.exp_pos _) (inv_pos.mpr (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hb))))

theorem scalarZ_bound (m ν : ℕ) (hb : 0 < β) : scalarZ m ν β ≤ wall ν β := by
  have hh := hasSum_geometric_of_lt_one (Real.exp_pos (-β)).le
    (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hb))
  have hk := hh.mul_left (Real.exp (β*(ν+1:ℝ)))
  rw [wall,← hk.tsum_eq]
  refine le_trans (b := ∑ j : Digit m, Real.exp (β*(ν+1:ℝ))*Real.exp (-β)^j.val)
    (sum_le_sum fun j _ => ?_) ?_
  · rw [← Real.exp_nat_mul,← Real.exp_add,Real.exp_le_exp]
    have he : -(((j.val:ℝ)-ν)^2) ≤ (ν:ℝ)+1-j.val := by
      nlinarith [sq_nonneg ((j.val:ℝ)-ν-1/2)]
    linarith [mul_le_mul_of_nonneg_left he hb.le]
  rw [Fin.sum_univ_eq_sum_range (fun j => Real.exp (β*(ν+1:ℝ))*Real.exp (-β)^j)]
  exact hk.summable.sum_le_tsum _ (fun _ _ => by positivity)

theorem scalarZ_floor (h : ν ≤ m+1) (β : ℝ) : 1 ≤ scalarZ m ν β := by
  let j : Digit m := ⟨ν,by omega⟩
  refine le_trans ?_ (single_le_sum (f := fun j : Digit m => Real.exp (-β*((j.val:ℝ)-ν)^2))
    (fun _ _ => (Real.exp_pos _).le) (mem_univ j))
  simp [j]

end QXY.Bose
