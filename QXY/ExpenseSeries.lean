module

public import QXY.Expense
public import QXY.Deflate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Finite and infinite sums of functions with controlled action on signed moments. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Mark

open QXY.Ray

variable {I : Type} {S : Finset I} {a b y M : ℝ} {h f g : Finset I → ℝ}

theorem Expense.sub (hf : Expense S y f a) (hg : Expense S y g b) :
    Expense S y (fun A => f A-g A) (a+b) := by
  simpa [sub_eq_add_neg] using hf.add ((constant S y (-1)).mul hg)

theorem Expense.scale (hf : Expense S y f a) (r : ℝ) :
    Expense S y (fun A => r * f A) (|r| * a) := (constant ..).mul hf

theorem expense_sum {J : Type} (U : Finset J) (F : J → Finset I → ℝ) (c : J → ℝ)
    (h : ∀ i ∈ U, Expense S y (F i) (c i)) :
    Expense S y (fun A => ∑ i ∈ U, F i A) (∑ i ∈ U, c i) := by
  induction U using Finset.induction_on with
  | empty => simpa using constant S y 0
  | @insert j U hj ih =>
    simpa only [sum_insert hj] using (h j (mem_insert_self ..)).add
      (ih fun i hi => h i (mem_insert_of_mem hi))

theorem expense_series (F : ℕ → Finset I → ℝ) (c : ℕ → ℝ)
    (hF : ∀ i, Expense S y (F i) (c i))
    (hs : ∀ A ⊆ S, HasSum (fun k => F k A) (f A)) (ht : HasSum c a) :
    Expense S y f a := by
  refine ⟨hasSum_le (fun k => (hF k).nn) (hasSum_zero (β := ℕ)) ht,fun {h M} hM hp T => ?_⟩
  have he : HasSum (fun k => mass S (fun A => h A*F k A) T) (mass S (fun A => h A*f A) T) :=
    hasSum_sum (s := S.powerset) (f := fun A k => h A*F k A*bit (T ⊆ A))
      (fun A hA => ((hs A (mem_powerset.mp hA)).mul_left _).mul_right _)
  have hl := (ht.mul_left M).mul_right (y^T.card)
  exact abs_le.mpr ⟨hasSum_le (fun k => (abs_le.mp ((hF k).act hM hp T)).1) hl.neg he,
    hasSum_le (fun k => (abs_le.mp ((hF k).act hM hp T)).2) he hl⟩

theorem exp_diff_series (x : ℝ) :
    HasSum (fun k : ℕ => poisson x k - if k = 0 then 1 else 0) (Real.exp x - 1) :=
  (poisson_total x).sub (hasSum_ite_eq 0 1)

theorem Expense.exp_sub_one (hf : Expense S y f a) :
    Expense S y (fun A => Real.exp (f A)-1) (Real.exp a-1) := by
  refine expense_series (fun k A => poisson (f A) k - if k = 0 then 1 else 0) _
    (fun k => ?_) (fun A _ => exp_diff_series _) (exp_diff_series a)
  cases k with
  | zero => simpa [poisson] using constant S y 0
  | succ k =>
    simpa only [poisson,ite_eq_right (Nat.succ_ne_zero k),sub_zero,div_eq_inv_mul,
      abs_of_nonneg (show 0 ≤ (↑(k+1).factorial:ℝ)⁻¹ by positivity)] using
      (hf.pow (k+1)).scale ((k+1).factorial:ℝ)⁻¹

end QXY.Mark
