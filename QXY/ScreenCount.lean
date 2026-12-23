module

public import QXY.AvailableCount
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The two-endpoint penalty and time screen have a common lower law. -/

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

def fixedFee (z : ℕ × ℕ) := exposure (z.1+z.2-26) * exposure (z.1+z.2-26)
def twinFee (z : ℕ × ℕ) := bit (compatible z.1 z.2) * fixedFee z
def screenLaw (z : Duo d) := safeClock z.1 * safeClock z.2 * twinFee (counts z)
def settled (d : ℕ) (z : ℕ × ℕ) :=
  afterTime d z.1 * afterTime d z.2 * twinFee z

theorem fee_nn (z : ℕ × ℕ) : 0 ≤ twinFee z :=
  mul_nonneg (bit_nn _) (mul_nonneg (exposure_pos _).le (exposure_pos _).le)
theorem fee_le (z : ℕ × ℕ) : twinFee z ≤ 1 :=
  (mul_le_of_le_one_left (mul_nonneg (exposure_pos _).le (exposure_pos _).le) (bit_le _)).trans
    ((mul_le_of_le_one_right (exposure_pos _).le (exposure_le _)).trans (exposure_le _))

theorem screen_eq (z : Duo d) :
    screenLaw z = pairLaw z * (bit (passes z.1 z.2)*fixedFee (counts z)) := by
  simp only [screenLaw,pairLaw,safeClock,twinFee,counts,passes,bit_and]
  ring

theorem screen_weight (d : ℕ) : Weight (screenLaw (d:=d)) :=
  ((safe_clock_weight d).pair (safe_clock_weight d)).test
    (fun z => fee_nn (counts z)) (fun z => fee_le (counts z))

theorem settled_push (d : ℕ) : Push (screenLaw (d:=d)) counts (settled d) :=
  ((safe_push d).pair (safe_clock_weight d) (safe_push d) (safe_clock_weight d)).test twinFee

theorem settled_weight (d : ℕ) : Weight (settled d) :=
  (settled_push d).weight (screen_weight d)

theorem settled_comm (d a b : ℕ) : settled d (a,b) = settled d (b,a) := by
  have hh : compatible a b ↔ compatible b a := by unfold compatible; omega
  simp only [settled,twinFee,fixedFee,hh,mul_comm (afterTime d a),add_comm a]

theorem time_pair (d : ℕ) (h : k+l ≤ 26) :
    tinyLoss ≤ visibility d k*visibility d l := by
  have hh (k : ℕ) (h : k ≤ 26) : tinyLoss ≤ visibility d k := by
    have he := visible d k
    rwa [timeShare,ite_eq_left h] at he
  rcases le_or_gt k 16 with hk|hk
  · rw [free_mass d hk,one_mul]; exact hh _ (by omega)
  rw [free_mass d (show l ≤ 16 by omega),mul_one]
  exact hh _ (by omega)

end QXY.Mosaic
