module

public import QXY.DirectedSlab
public import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Represent a complex matrix by a real block matrix, preserving products and adjoints. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Mark

open Matrix NormedSpace
open scoped Matrix.Norms.Operator ComplexConjugate

variable {D : Type} [Fintype D] [DecidableEq D]
  {A B : Matrix D D ℝ} {X Y U : Matrix D D ℂ} {z : ℂ} {r s : ℝ}

def red (X : Matrix D D ℂ) := X.map Complex.re
def blue (X : Matrix D D ℂ) := X.map Complex.im

def planeMat (X : Matrix D D ℂ) : Matrix (D ⊕ D) (D ⊕ D) ℝ :=
  fromBlocks (red X) (-blue X) (blue X) (red X)

omit [DecidableEq D] in
theorem red_prod (X Y : Matrix D D ℂ) :
    red (X*Y) = red X*red Y-blue X*blue Y := by
  ext i j
  simp [red,blue,Matrix.mul_apply,Complex.mul_re,Finset.sum_sub_distrib]

omit [DecidableEq D] in
theorem blue_prod (X Y : Matrix D D ℂ) :
    blue (X*Y) = red X*blue Y+blue X*red Y := by
  ext i j
  simp [red,blue,Matrix.mul_apply,Complex.mul_im,Finset.sum_add_distrib]

def realBlocks (D : Type) [Fintype D] [DecidableEq D] :
    Matrix D D ℂ →+* Matrix (D ⊕ D) (D ⊕ D) ℝ where
  toFun := planeMat
  map_zero' := by ext i j; cases i <;> cases j <;> simp [planeMat,red,blue]
  map_one' := by
    have ha : red (1 : Matrix D D ℂ) = 1 := by ext i j; by_cases h : i = j <;> simp [red,Matrix.one_apply,h]
    have hb : blue (1 : Matrix D D ℂ) = 0 := by ext i j; by_cases h : i = j <;> simp [blue,h]
    rw [planeMat,ha,hb,neg_zero,fromBlocks_one]
  map_add' X Y := by ext i j; cases i <;> cases j <;> simp [planeMat,red,blue,add_comm]
  map_mul' X Y := by
    simp only [planeMat,red_prod,blue_prod,fromBlocks_multiply,Matrix.neg_mul,Matrix.mul_neg,
      neg_add,sub_eq_add_neg]
    rw [add_comm (-(blue X*blue Y)),add_comm (blue X*red Y),add_comm (-(red X*blue Y))]

theorem block_adj (X : Matrix D D ℂ) : realBlocks D (Xᴴ) = (realBlocks D X)ᵀ := by
  ext i j
  cases i <;> cases j <;> simp [realBlocks,planeMat,red,blue]

theorem block_trace (X : Matrix D D ℂ) : (realBlocks D X).trace = 2 * X.trace.re := by
  simp [trace,Fintype.sum_sum_type,realBlocks,planeMat,red,two_mul]

theorem block_exp (X : Matrix D D ℂ) : realBlocks D (exp X) = exp (realBlocks D X) := by
  refine NormedSpace.map_exp (realBlocks D) ?_ X
  refine continuous_matrix fun i j => ?_
  cases i <;> cases j <;> simp [realBlocks,planeMat,red,blue] <;> fun_prop

end QXY.Mark
