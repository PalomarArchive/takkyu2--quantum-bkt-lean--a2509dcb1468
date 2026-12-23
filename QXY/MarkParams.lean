module

public import QXY.Burst
public import QXY.NormalGoal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Short time interval and defect budget for the marked construction. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Mark

open QXY.Ray QXY.Rough

variable {m n : ℕ} {a c : ℝ}

def budget : ℝ := 1/100000000

theorem budget_pos : 0 < budget := by norm_num [budget]
theorem budget_le : budget ≤ 1 := by norm_num [budget]

def span (m : ℕ) := 12 / cap m ^ 2

theorem span_pos (m : ℕ) : 0 < span m := by
  have hc := cap_pos m
  exact div_pos (by norm_num) (by positivity)

def Grant (a b : ℝ) (E : Background m n) (F : Site n → Test E) :=
  ∀ S : Finset (Site n), S.Nonempty →
    Ray.observe a E (fun i u => ∀ x ∈ S, F x i u) < (budget*b)^S.card * amount a E

theorem exp_bound {k : ℕ} {v : ℝ} (h : (k:ℝ)*0.693148 ≤ v) :
    Real.exp (-v) ≤ ((2:ℝ)^k)⁻¹ := by
  rw [Real.exp_neg]
  rw [← one_div,← one_div]
  apply one_div_le_one_div_of_le (by positivity)
  rw [← Real.log_le_iff_le_exp (by positivity),Real.log_pow]
  exact le_trans (mul_le_mul_of_nonneg_left
    (by linarith [Real.log_two_lt_d9]) (Nat.cast_nonneg _)) h

end QXY.Mark
