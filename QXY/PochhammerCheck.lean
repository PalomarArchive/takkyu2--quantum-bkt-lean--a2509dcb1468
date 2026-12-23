module

public import QXY.EarnedLoss
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Integer certificate for the stopping line. Ratios of falling factorials cancel the common denominator. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Polar

def checkSlope (j : ℕ) : Prop :=
  (3*j-105).descFactorial 50 * Nat.descFactorial 123 50 ≤
    j.descFactorial 50 * Nat.descFactorial 266 50

instance decSlope (j : ℕ) : Decidable (checkSlope j) := by unfold checkSlope; infer_instance

set_option maxRecDepth 2048 in
set_option maxHeartbeats 800000 in
theorem slope_ok : ∀ j : Fin 70, checkSlope (j.val+53) := by decide

theorem binom_scale :
    2^99 * 5^50 ≤ (Nat.choose 123 50) * 4^50 := by
  apply Nat.le_of_mul_le_mul_left _ (Nat.factorial_pos 50)
  rw [← mul_assoc _ (Nat.choose ..),← Nat.descFactorial_eq_factorial_mul_choose]
  decide

end QXY.Polar
