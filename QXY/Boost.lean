module

public import QXY.HeatSlope
public import QXY.Gauge
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! An exponential weight on the diagonal converts the kinetic energy into a cosh-weighted row sum. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Rough

open Matrix NormedSpace QXY.Ray

variable {I : Type} [Fintype I] [DecidableEq I] {A : Matrix I I ℝ}

theorem kernel_energy (ha : A.IsSymm) (i j : I) (u v : ℝ) :
    2*u*v*(exp A) i j ≤ u^2*(exp A) i i + v^2*(exp A) j j := by
  let X := exp ((1/2:ℝ) • A)
  have hx : X*Xᵀ = exp A := by
    unfold X
    rw [← Matrix.exp_transpose,transpose_smul,ha.eq,exp_half]
  simp only [← hx,Matrix.mul_apply,transpose_apply,mul_sum,← sum_add_distrib]
  exact sum_le_sum fun k _ => by nlinarith [sq_nonneg (u*X i k-v*X j k)]

theorem boost_entry (ha : A.IsSymm) (i j : I) (u v : ℝ) :
    (Real.exp u + Real.exp v)*(exp A) i j ≤ Real.cosh ((u-v)/2)*
      (Real.exp u*(exp A) i i + Real.exp v*(exp A) j j) := by
  have he : Real.cosh ((u-v)/2) * (2*Real.exp (u/2)*Real.exp (v/2)) =
      Real.exp u + Real.exp v := by
    rw [Real.cosh_eq,show 2*Real.exp (u/2)*Real.exp (v/2) =
      2*(Real.exp (u/2)*Real.exp (v/2)) by ring,← Real.exp_add,
      div_mul_eq_mul_div,mul_left_comm _ 2,add_mul,← Real.exp_add,← Real.exp_add,
      show (u-v)/2+(u/2+v/2)=u by ring,show -((u-v)/2)+(u/2+v/2)=v by ring]
    ring
  have hh (x : ℝ) : Real.exp (x/2)^2 = Real.exp x := by rw [sq,← Real.exp_add,add_halves]
  rw [← he,mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (Real.cosh_pos _).le
  simpa only [hh] using kernel_energy ha i j (Real.exp (u/2)) (Real.exp (v/2))

def boost (A : Matrix I I ℝ) (f : I → ℝ) (i : I) :=
  ∑ j, A i j * Real.cosh ((f i-f j)/2)

omit [DecidableEq I] in
theorem doubled_sum (w : I → I → ℝ) :
    2*(∑ i, ∑ j, w i j) = ∑ i, ∑ j, (w i j + w j i) := by
  simp only [sum_add_distrib,two_mul]
  congr 1
  exact sum_comm

theorem boost_upper (ha : A.IsSymm) (hn : PositiveEntries A) (t : ℝ) (f : I → ℝ) :
    (exp (t • A) * (A * diagonal (Real.exp ∘ f))).trace ≤
      ∑ i, Real.exp (f i) * (exp (t • A)) i i * boost A f i := by
  have hs : (exp (t • A)).IsSymm := by rw [IsSymm,← Matrix.exp_transpose,transpose_smul,ha.eq]
  rw [← Matrix.mul_assoc]
  simp only [trace,diag_apply,mul_diagonal,Function.comp_apply]
  simp only [boost,Matrix.mul_apply,sum_mul,mul_sum]
  apply le_of_mul_le_mul_left _ (show (0:ℝ)<2 by norm_num)
  rw [doubled_sum,doubled_sum]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  rw [show A j i = A i j from congrFun (congrFun ha.eq i) j,
    show (exp (t • A)) j i = (exp (t • A)) i j from congrFun (congrFun hs.eq i) j,
    show (f j-f i)/2=-((f i-f j)/2) by ring,Real.cosh_neg]
  linarith only [mul_le_mul_of_nonneg_left (boost_entry (ha.smul t) i j (f i) (f j)) (hn i j)]

end QXY.Rough
