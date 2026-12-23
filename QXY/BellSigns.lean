module

public import QXY.Bell
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Nonnegative traces of both kinds of local words, by four-dimensional arithmetic. -/

@[expose] public section
noncomputable section

open Classical Matrix Finset Complex
open scoped Kronecker

namespace QXY

set_option maxHeartbeats 1200000 in
theorem mixed_table (s : Color) :
    mixU * mixed fundamental s = complexify (mixEdge s) * mixU := by
  obtain ⟨i,j⟩ := s
  apply color_ext
  intro a b c d
  simp only [Matrix.mul_apply,Fintype.sum_prod_type,Fintype.sum_bool]
  cases i <;> cases j <;> cases a <;> cases b <;> cases c <;> cases d <;>
    norm_num [mixed,fundamental,replicated,replica_zero,replica_one,atom,chirality,
      branch,mixU,four,Matrix.kronecker_apply,Matrix.one_apply,Matrix.smul_apply,
      complexify_apply,mixEdge,legA,legB,I_mul_I]

set_option maxHeartbeats 1600000 in
theorem cartesian_table (s : Color) :
    cartU * cartesian fundamental s = complexify (cartEdge s) * cartU := by
  obtain ⟨i,j⟩ := s
  apply color_ext
  intro a b c d
  simp only [Matrix.mul_apply,Fintype.sum_prod_type,Fintype.sum_bool]
  cases i <;> cases j <;> cases a <;> cases b <;> cases c <;> cases d <;>
    norm_num [cartesian,mixed,fundamental,replicated,replica_zero,replica_one,atom,chirality,
      branch,cartU,four,Matrix.kronecker_apply,Matrix.one_apply,Matrix.smul_apply,
      complexify_apply,cartEdge,legA,legB,I_mul_I] <;> ring_nf

theorem mixed_nn (m : ℕ) (w : List Color) :
    RealNN (w.map (mixed (physical m))).prod.trace :=
  local_cone (linked_mixed m) mix_inv (mul_eq_one_comm.mp mix_inv) mixed_table mixEdge_nn w

theorem cartesian_nn (m : ℕ) (w : List Color) :
    RealNN (w.map (cartesian (physical m))).prod.trace :=
  local_cone (linked_cartesian m) cart_inv (mul_eq_one_comm.mp cart_inv)
    cartesian_table cartEdge_nn w

end QXY
