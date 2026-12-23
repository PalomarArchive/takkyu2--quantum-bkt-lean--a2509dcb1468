module

public import QXY.CurrentSlice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The unconditional and screened laws of the paired clocks. -/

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

def pairLaw (z : Duo d) := clock speed z.1 * clock speed z.2
def countLaw (z : ℕ × ℕ) := weighted z.1 * weighted z.2

theorem pair_weight (d : ℕ) : Weight (pairLaw (d:=d)) :=
  (clock_weight speed_pos.le d).pair (clock_weight speed_pos.le d)
theorem count_weight : Weight countLaw := weighted_law.pair weighted_law

theorem speed_push (d : ℕ) : Push (clock speed (d:=d)) Sigma.fst weighted := by
  apply push_clock
  intro k
  change (∑ _v : Times d k, weighted k / (Fintype.card (Times d k):ℝ)) = _
  rw [sum_const,card_univ,nsmul_eq_mul]
  exact mul_div_cancel₀ _ (by positivity : (Fintype.card (Times d k):ℝ) ≠ 0)

def counts (z : Duo d) := (z.1.1,z.2.1)

theorem pair_counts (d : ℕ) : Push (pairLaw (d:=d)) counts countLaw :=
  (speed_push d).pair (clock_weight speed_pos.le d) (speed_push d) (clock_weight speed_pos.le d)

theorem full_income (d : ℕ) (j : ℤ) :
    portion j.natAbs*slice netCount (pairLaw (d:=d)) j ≤ basis j := by
  have h := (pair_counts d).trans (pair_weight d) (to_slice current count_weight)
  have hg : slice netCount (pairLaw (d:=d)) j = slice current countLaw j := (h j).tsum_eq
  rw [hg,basis_abs]
  exact earned _ (slice_series (to_slice current count_weight) (fun _ _ => mul_comm _ _) j)

def safeClock (w : Slot d) := clock speed w*bit (timed w)
def afterTime (d k : ℕ) := weighted k * visibility d k

theorem safe_clock_weight (d : ℕ) : Weight (safeClock (d:=d)) :=
  (clock_weight speed_pos.le d).mask timed

theorem safe_push (d : ℕ) : Push (safeClock (d:=d)) Sigma.fst (afterTime d) := by
  apply push_clock
  intro k
  change (∑ v : Times d k, (poisson speed k / (Fintype.card (Times d k):ℝ)) *
    bit (timed (d:=d) ⟨k,v⟩)) = _
  rw [← mul_sum,div_mul_eq_mul_div,mul_div_assoc]
  rfl

end QXY.Mosaic
