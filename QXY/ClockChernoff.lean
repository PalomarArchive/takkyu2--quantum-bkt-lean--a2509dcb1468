module

public import QXY.AlignedTime
public import QXY.BernoulliGrid
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Exact finite-grid Chernoff bound with a count-dependent positive integer test. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Mosaic

open QXY.Ray QXY.Pulse Real

variable {a b c d k l n i j r s : ℕ} {x y z t h u v q : ℝ}
open QXY.Mark
variable {I : Type} [Fintype I] {p l₀ b₀ : ℕ} {w : Slot d} {u₀ : Event I}

variable {C : Finset (Fin (ticks d))}

theorem visit_exp (C : Finset (Fin (ticks d))) (z : Times d k) (a : ℕ) :
    ((a:ℝ)+1)^visits C z = ∏ i, if z i ∈ C then (a:ℝ)+1 else 1 := by
  rw [← prod_filter,prod_const]
  rfl

theorem cell_sum (C : Finset (Fin (ticks d))) (a : ℕ) :
    (∑ i : Fin (ticks d), if i ∈ C then (a:ℝ)+1 else 1) = ticks d+a*(C.card:ℝ) := by
  have he (i : Fin (ticks d)) : (if i ∈ C then (a:ℝ)+1 else 1) =
      1+a*(if i ∈ C then 1 else 0) := by split <;> ring
  simp_rw [he]
  rw [sum_add_distrib,← mul_sum,sum_boole,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul,mul_one,show univ.filter (· ∈ C) = C by ext; simp]

theorem visit_power (a k : ℕ) (hn : 0 < n) (hc : n*C.card = j*ticks d) :
    uniform (Times d k) (fun z => ((a:ℝ)+1)^visits C z) = (((n:ℝ)+a*j)/n)^k := by
  change (∑ z : Times d k, ((a:ℝ)+1)^visits C z) / (Fintype.card (Times d k):ℝ) = _
  simp_rw [visit_exp]
  rw [← Fintype.prod_sum (fun _ : Fin k => fun i => if i ∈ C then (a:ℝ)+1 else 1)]
  simp only [cell_sum,prod_const,card_univ,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow]
  have he : (n:ℝ)*C.card = j*(ticks d:ℝ) := by exact_mod_cast hc
  have := NeZero.pos (ticks d)
  rw [← div_pow]
  congr 1; field_simp
  linarith only [congrArg (fun y : ℝ => a*y) he]

theorem overload (a k l : ℕ) (hn : 0 < n) (hc : n*C.card = j*ticks d) :
    uniform (Times d k) (fun z => bit (¬visits C z < l)) ≤
      ((n:ℝ)+a*j)^k / (n^k*((a:ℝ)+1)^l) := by
  have he (z : Times d k) : ((a:ℝ)+1)^l * bit (¬visits C z < l) ≤ ((a:ℝ)+1)^visits C z := by
    by_cases h : visits C z < l
    · rw [bit_false (not_not.mpr h),mul_zero]; positivity
    rw [bit_true h,mul_one]
    exact pow_le_pow_right₀ (by simp) (le_of_not_gt h)
  have h := (uniform (Times d k)).mono he
  rw [Mean.scale,visit_power a k hn hc,div_pow] at h
  rw [← div_div,le_div_iff₀' (by positivity)]
  exact h

end QXY.Mosaic
