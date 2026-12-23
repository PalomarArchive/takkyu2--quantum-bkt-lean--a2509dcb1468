module

public import QXY.DirectedSlab
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A supporting plane inequality at a finite trace, obtained from the short-time trace comparison. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Bose

open Matrix NormedSpace Filter Topology QXY.Mark
open scoped Matrix.Norms.Operator

variable {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
  {A B : Matrix I I ℝ} {r : ℝ}

theorem tangent_zero (ha : A.IsSymm) (hb : B.IsSymm)
    (h : (exp B).trace ≤ (exp A).trace) :
    (exp A * (B-A)).trace ≤ 0 := by
  let f (x : ℝ) := (exp (x • B) * exp ((1-x) • A)).trace
  have hg : HasDerivAt f (exp A * (B-A)).trace 0 := by
    have hb' := hasDerivAt_exp_smul_const B (0:ℝ)
    have ha' := (hasDerivAt_exp_smul_const A (1-(0:ℝ))).scomp 0
      ((hasDerivAt_id' (0:ℝ)).const_sub 1)
    have hd := (traceLinearMap I ℝ ℝ).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt
      (0:ℝ) (hb'.mul ha')
    convert hd using 1
    · rfl
    change _ = Matrix.trace (exp ((0:ℝ) • B) * B * exp ((1-(0:ℝ)) • A) + exp ((0:ℝ) • B) * ((-(1:ℝ)) • (exp ((1-(0:ℝ)) • A)*A)))
    simp only [zero_smul,exp_zero,one_mul,sub_zero,one_smul,neg_smul,
      Matrix.mul_sub,trace_sub,trace_add,trace_neg]
    rw [trace_mul_comm B]
    ring
  refine le_of_tendsto (hasDerivAt_iff_tendsto_slope_left_right.mp hg).2 ?_
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))] with x hx hx'
  have hx₀ : 0 < x := hx
  have hx₁ : x < 1 := hx'
  have hh := chip_pair B A hx₀.le hx₁.le
  rw [symm_fixed ha,symm_fixed hb,max_eq_right h] at hh
  have he : f 0 = (exp A).trace := by simp [f]
  rw [slope_def_field,he,sub_zero]
  exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hh) hx₀.le

theorem tangent (ha : A.IsSymm) (hb : B.IsSymm)
    (h : (exp B).trace ≤ Real.exp r * (exp A).trace) :
    (exp A * (B-A)).trace ≤ r * (exp A).trace := by
  have hs : (B - r • (1 : Matrix I I ℝ)).IsSymm :=
    hb.sub (Matrix.isSymm_one.smul _)
  have hh : (exp (B - r • (1 : Matrix I I ℝ))).trace ≤ (exp A).trace := by
    have he := trim B 1 r
    simp only [one_smul,mul_one] at he
    rw [he,trace_smul,smul_eq_mul,Real.exp_neg,inv_mul_le_iff₀ (Real.exp_pos _)]
    exact h
  have he := tangent_zero ha hs hh
  rw [sub_right_comm,Matrix.mul_sub, Matrix.mul_smul,mul_one,trace_sub,trace_smul,smul_eq_mul] at he
  exact sub_nonpos.mp he

end QXY.Bose
