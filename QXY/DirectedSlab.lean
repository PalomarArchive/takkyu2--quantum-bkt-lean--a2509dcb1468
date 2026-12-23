module

public import QXY.TimeBoard
public import QXY.PressureTrial
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Directed exponential moments on a single short interval with a symmetric exterior. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Mark

open Filter Topology Matrix NormedSpace QXY.Ray
open scoped Matrix.Norms.Operator

variable {I : Type} [Fintype I] [DecidableEq I] {A B : Matrix I I ℝ} {r : ℝ}

omit [DecidableEq I] in
theorem symm_cost (h : Bound B r) : Bound (symmPart B) r := by
  refine ⟨(h.1.smul (by norm_num : (0:ℝ) ≤ 1/2)).add
    (h.1.transpose.smul (by norm_num)),fun i => ?_,fun i => ?_⟩ <;>
    simp only [symmPart,Matrix.add_apply,Matrix.smul_apply,transpose_apply,
      smul_eq_mul,sum_add_distrib,← mul_sum] <;> linarith [h.2.1 i,h.2.2 i]

omit [Fintype I] [DecidableEq I] in
theorem symm_fixed (ha : A.IsSymm) : symmPart A = A := by
  rw [symmPart,ha.eq,← add_smul,add_halves,one_smul]

theorem trim (A : Matrix I I ℝ) (a r : ℝ) :
    exp (a • (A - r • (1 : Matrix I I ℝ))) = Real.exp (-(r*a)) • exp (a • A) := by
  rw [smul_sub,smul_smul,sub_eq_add_neg,← neg_smul,
    Matrix.exp_add_of_commute _ _ ((Commute.one_right _).smul_right _),exp_scalar_id,
    Matrix.mul_smul,mul_one,mul_comm a]

theorem end_cost (hA : A.IsSymm) (h : Bound B r) {t : ℝ} (ht : 0 ≤ t) :
    (exp (symmPart (t • (A+B - r • (1 : Matrix I I ℝ))))).trace ≤
      (exp (t • A)).trace := by
  have e : symmPart (t • (A+B - r • (1 : Matrix I I ℝ))) =
      t • (A+symmPart B - r • (1 : Matrix I I ℝ)) := by
    ext i j
    simp only [symmPart,transpose_smul,transpose_sub,transpose_add,hA.eq,transpose_one,
      Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul]
    ring
  have hs : (symmPart B).IsSymm := by
    rw [IsSymm,symmPart,transpose_add,transpose_smul,transpose_smul,transpose_transpose,add_comm]
  rw [e,trim,trace_smul,smul_eq_mul,Real.exp_neg,inv_mul_le_iff₀ (Real.exp_pos _),
    smul_add,mul_comm r]
  exact pressure_cost (hA.smul _) (hs.smul _) ((symm_cost h).smul ht)

theorem directed_slab [Nonempty I] {a c : ℝ} (ha : 0 < a) (hc : 0 ≤ c)
    (hA : A.IsSymm) (h : Bound B r) :
    (exp (a • (A+B))*exp (c • A)).trace ≤
      Real.exp (r*a)*(exp ((a+c) • A)).trace := by
  let t := a+c
  have ht : 0 < t := add_pos_of_pos_of_nonneg ha hc
  have hg := chip_pair (t • (A+B - r • (1 : Matrix I I ℝ))) (t • A)
    (div_nonneg ha.le ht.le) ((div_le_one ht).mpr (le_add_of_nonneg_right hc))
  rw [smul_smul,div_mul_cancel₀ _ ht.ne',smul_smul,sub_mul,div_mul_cancel₀ _ ht.ne',
    one_mul,show t-a=c from add_sub_cancel_left ..,trim,Matrix.smul_mul,trace_smul,
    smul_eq_mul,Real.exp_neg,inv_mul_le_iff₀ (Real.exp_pos _),symm_fixed (hA.smul _)] at hg
  exact hg.trans (mul_le_mul_of_nonneg_left (max_le (end_cost hA h ht.le) le_rfl) (Real.exp_pos _).le)

end QXY.Mark
