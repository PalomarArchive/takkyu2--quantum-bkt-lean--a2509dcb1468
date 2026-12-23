module

public import QXY.StarField
public import QXY.PositiveMark
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A logarithmic increment estimate implies positivity of the amplitude split. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Mark

open QXY.Ray

variable {I : Type} {S : Finset I} {a b y M : ℝ} {h f g : Finset I → ℝ}

variable {u v : ℝ} {i : I}

namespace Field

variable (F : Field I) {N : ℕ} {R z : ℝ}

def charge (i : I) (S A : Finset I) :=
  logAmp (F.atHop i A) +
  ∑ j ∈ S, bit (j ∈ A) * (logAmp (F.atHop j (insert i A))-logAmp (F.atHop j A))

theorem exp_logAmp (u : ℝ) (hu : |u| < 1) :
    Real.exp (logAmp u) = Real.sqrt (1-u^2) := by
  have ht : 0 < 1-u^2 := by rw [← sq_abs]; nlinarith [abs_nonneg u]
  apply (sq_eq_sq₀ (Real.exp_pos _).le (Real.sqrt_nonneg _)).mp
  rw [Real.sq_sqrt ht.le,sq,← Real.exp_add,logAmp,add_halves,Real.exp_log ht]

theorem log_prod (hy : 1 ≤ y) (hr : R < 1) {A : Finset I}
    (ha : |F.c|+(A.card:ℝ)*(F.h*y) ≤ R) :
    F.weight A = Real.exp (∑ j ∈ A, logAmp (F.atHop j A)) := by
  rw [Real.exp_sum,weight]
  exact prod_congr rfl fun j _ =>
    (exp_logAmp _ ((((F.eval_cost hy j A).eval hy (Subset.refl A)).trans ha).trans_lt hr)).symm

theorem add_site (hy : 1 ≤ y) (hr : R < 1) (h : |F.c|+(S.card+1:ℝ)*(F.h*y) ≤ R)
    (hi : i ∉ S) (A : Finset I) (ha : A ⊆ S) :
    F.weight (insert i A) = F.weight A * (1 + (Real.exp (F.charge i S A)-1)) := by
  have hn : 0 ≤ F.h*y := mul_nonneg F.nn (by linarith)
  have hn' : (A.card:ℝ) ≤ S.card := by exact_mod_cast card_le_card ha
  have he := mt (@ha i) hi
  have h₁ : |F.c|+((insert i A).card:ℝ)*(F.h*y) ≤ R := by
    rw [card_insert_of_notMem he,Nat.cast_add,Nat.cast_one]
    exact le_trans (by gcongr) h
  have h₂ : |F.c|+(A.card:ℝ)*(F.h*y) ≤ R := by
    linarith [mul_le_mul_of_nonneg_right hn' hn]
  rw [F.log_prod hy hr h₁,F.log_prod hy hr h₂,add_sub_cancel,← Real.exp_add,charge,
    sum_insert he,F.atHop_insert _ he,F.zero,add_zero]
  congr 1
  rw [← sum_subset ha (f := fun j => bit (j ∈ A) *
      (logAmp (F.atHop j (insert i A))-logAmp (F.atHop j A))) (by
        intro j _ hj; rw [bit_false hj,zero_mul])]
  have hx (j : I) (hj : j ∈ A) : bit (j ∈ A) *
      (logAmp (F.atHop j (insert i A))-logAmp (F.atHop j A)) =
      logAmp (F.atHop j (insert i A))-logAmp (F.atHop j A) := by rw [bit_true hj,one_mul]
  rw [sum_congr rfl hx,sum_sub_distrib]
  ring

theorem charge_bound (hy : 1 ≤ y) (hr : R < 1)
    (h : |F.c|+(S.card+1:ℝ)*(F.h*y) ≤ R) (hi : i ∉ S) :
    Expense S y (F.charge i S)
      (R^2/2*(1-R^2)⁻¹ + S.card*(y*(R*F.h*(1-R^2)⁻¹))) := by
  have hh := expense_sum S _ _
      (fun j _ => (coordinate S hy j).mul (F.insert_cost hy hr h hi j))
  rw [sum_const,nsmul_eq_mul] at hh
  have he := (F.eval_cost hy i S).up (b := R) (by linarith)
    (by linarith [mul_nonneg F.nn (zero_le_one.trans hy)])
  exact (expense_log hy hr he).add hh

end Field

end QXY.Mark
