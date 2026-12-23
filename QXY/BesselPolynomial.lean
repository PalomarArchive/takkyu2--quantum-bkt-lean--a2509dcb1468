module

public import QXY.ExactScan
public import QXY.ClockKernel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Factorial denominators in the finite Poisson sum. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Rough

open QXY.Ray

theorem denom_pos (j k : ℕ) : 0 < (denominator j k:ℝ) := by
  unfold denominator
  positivity

theorem denom_step (j k : ℕ) : denominator j (k+1) =
    (j+(k+1)) * (k+1) * denominator j k := by
  rw [denominator,denominator,← Nat.add_assoc,Nat.factorial_succ,Nat.factorial_succ]
  ring

end QXY.Rough
