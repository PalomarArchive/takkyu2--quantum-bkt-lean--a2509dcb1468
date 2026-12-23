module

public import QXY.ExpenseLog
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Linear dependence of the midpoint magnetization on a subset of the hops. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Mark

open QXY.Ray

variable {I : Type} {S : Finset I} {a b y M : ℝ} {h f g : Finset I → ℝ}

variable {u v : ℝ} {i : I}

structure Field (I : Type) where
  c : ℝ
  h : ℝ
  a : I → I → ℝ
  zero : ∀ i, a i i = 0
  abs : ∀ i j, |a i j| ≤ h
  nn : 0 ≤ h

namespace Field

variable (F : Field I) {R : ℝ}

def atHop (i : I) (A : Finset I) := F.c + ∑ j ∈ A, F.a i j

def weight (A : Finset I) := ∏ i ∈ A, Real.sqrt (1 - F.atHop i A ^ 2)

theorem atHop_insert (i : I) {j : I} {A : Finset I} (hj : j ∉ A) :
    F.atHop i (insert j A) = F.atHop i A + F.a i j := by
  rw [atHop,atHop,sum_insert hj]; ring

theorem eval_cost (hy : 1 ≤ y) (i : I) (S : Finset I) :
    Expense S y (F.atHop i) (|F.c| + S.card * (F.h*y)) := by
  have he : Expense S y (fun A => ∑ j ∈ S, F.a i j * bit (j ∈ A)) (S.card * (F.h*y)) := by
    have hh := expense_sum (S := S) (y := y) S
      (fun j A => F.a i j * bit (j ∈ A)) (fun _ => F.h*y)
      fun j _ => ((coordinate S hy j).scale _).up (by linarith)
        (mul_le_mul_of_nonneg_right (F.abs ..) (by linarith))
    simpa using hh
  refine ((constant S y F.c).add he).congr fun A ha => ?_
  rw [atHop,← sum_subset ha (f := fun j => F.a i j * bit (j ∈ A)) (by
    intro j _ hj; rw [bit_false hj,mul_zero])]
  exact congrArg (F.c + ·) (sum_congr rfl fun i hi => by rw [bit_true hi,mul_one])

theorem insert_cost (hy : 1 ≤ y) (hr : R < 1) (h : |F.c|+(S.card+1:ℝ)*(F.h*y) ≤ R)
    (hi : i ∉ S) (j : I) :
    Expense S y (fun A => logAmp (F.atHop j (insert i A))-logAmp (F.atHop j A))
      (R*F.h*(1-R^2)⁻¹) := by
  have hlo : 0 ≤ y := zero_le_one.trans hy
  have hh : F.h ≤ F.h*y := le_mul_of_one_le_right F.nn hy
  have hx := F.eval_cost hy j S
  have hv := constant S y (F.a j i)
  have hu : Expense S y (fun A => F.atHop j (insert i A)) R :=
    ((hx.add hv).up hlo (by linarith [F.abs j i])).congr fun A ha =>
      (F.atHop_insert j (mt (@ha i) hi)).symm
  refine expense_log_diff hy hr hu (hx.up hlo (by linarith [F.nn])) ?_
  exact (hv.up hlo (F.abs _ _)).congr fun A ha => by
    rw [atHop_insert _ _ (mt (@ha i) hi),add_sub_cancel_left]

end Field

end QXY.Mark
