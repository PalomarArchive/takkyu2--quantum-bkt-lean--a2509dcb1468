module

public import QXY.ScreenSeries
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! An endpoint mask depends on the other three colors only through two local allowances. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Mosaic

open QXY.Ray QXY.Pulse Real

variable {a b c d k l n i j r s : ℕ} {x y z t h u v q : ℝ}
open QXY.Mark
variable {I : Type} [Fintype I] {p l₀ b₀ : ℕ} {w : Slot d} {u₀ : Event I}
open QXY.Rough
variable {j₀ : ℤ} {z₀ : Duo d}

structure Endpoint where
  free : ℕ
  space : ℝ
  credit : 26 ≤ free

namespace Endpoint
variable (X : Endpoint)

def clearTime (z : Duo d) :=
  (z.1.1:ℝ) ≤ X.space ∧ (z.2.1:ℝ) ≤ X.space

def loss (z : Duo d) := exposure (z.1.1+z.2.1-X.free)
def accept (z : Duo d) := X.loss z * bit (X.clearTime z ∨ passes z.1 z.2)

theorem accept_nn (z : Duo d) : 0 ≤ X.accept z :=
  mul_nonneg (exposure_pos _).le (bit_nn _)

theorem accept_le (z : Duo d) : X.accept z ≤ 1 :=
  (mul_le_of_le_one_right (exposure_pos _).le (bit_le _)).trans (exposure_le _)

theorem accept_loss (z : Duo d) : X.accept z ≤ X.loss z :=
  mul_le_of_le_one_right (exposure_pos _).le (bit_le _)

theorem accept_all (h : X.clearTime z₀) (hk : z₀.1.1+z₀.2.1 ≤ X.free) :
    X.accept z₀ = 1 := by
  rw [accept,loss,bit_true (Or.inl h),mul_one,Nat.sub_eq_zero_of_le hk,exposure_zero]

theorem shadow_le (z : Duo d) : exposure (z.1.1+z.2.1-26) ≤ X.loss z := by
  have ht : (↑(z.1.1+z.2.1-X.free:ℕ):ℝ) ≤ ↑(z.1.1+z.2.1-26:ℕ) := by
    exact_mod_cast Nat.sub_le_sub_left X.credit _
  rw [loss,exposure,exposure,exp_le_exp,neg_le_neg_iff,siteBill,siteBill]
  linarith only [ht,pow_le_pow_left₀ (Nat.cast_nonneg _) ht 2]

theorem accepts (h : passes z₀.1 z₀.2) :
    exposure (z₀.1.1+z₀.2.1-26) ≤ X.accept z₀ := by
  rw [accept,bit_true (Or.inr h),mul_one]
  exact X.shadow_le _

theorem permits (h : X.accept z₀ ≠ 0) : X.clearTime z₀ ∨ passes z₀.1 z₀.2 := by
  by_contra he
  exact h (by rw [accept,bit_false he,mul_zero])

end Endpoint

end QXY.Mosaic
