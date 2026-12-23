module

public import QXY.Enclosure
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Positive site weights and their fair average after the 159-mark cutoff. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Mark

open QXY.Ray
variable {I : Type} {S : Finset I}

def fair (S : Finset I) (f : Finset I → ℝ) :=
  (1/2:ℝ)^S.card * ∑ A ∈ S.powerset, f A

namespace Field

variable (F : Field I)

def portion (A : Finset I) :=
  if F.narrow ∧ A.card ≤ 159 then 2^A.card * Zp (1/2) F.weight A else 0

def paid (S : Finset I) := fair S F.portion

theorem portion_nn (A : Finset I) : 0 ≤ F.portion A := by
  rw [portion]
  split
  next h => exact mul_nonneg (by positivity) (F.short_cap h.1 (by have := h.2; omega)).1.le
  exact le_rfl

theorem portion_le (A : Finset I) : F.portion A ≤ (59/50:ℝ)^A.card := by
  rw [portion]
  split
  next h =>
    have hh := mul_le_mul_of_nonneg_left (F.short_cap (S := A) h.1 (by have := h.2; omega)).2
      (show (0:ℝ) ≤ 2^A.card by positivity)
    rw [← mul_pow] at hh
    exact hh.trans_eq (by norm_num)
  positivity

theorem portion_bound (A : Finset I) : F.portion A ≤ (59/50:ℝ)^159 := by
  by_cases h : A.card ≤ 159
  · exact (F.portion_le _).trans (pow_le_pow_right₀ (by norm_num) h)
  simp [portion,h]; positivity

theorem portion_term (hm : F.narrow) {A S : Finset I} (ha : A ⊆ S) :
    (1/2:ℝ)^S.card * F.portion A =
    if A.card ≤ 159 then select (1/2) (Zp (1/2) F.weight) S A else 0 := by
  simp only [portion,and_iff_right hm]
  split
  next =>
    rw [select,← mul_assoc,show S.card = S.card-A.card+A.card from
      (Nat.sub_add_cancel (card_le_card ha)).symm,pow_add,mul_assoc _ _ ((2:ℝ)^A.card),
      ← mul_pow,show (1/2:ℝ)*2=1 by norm_num,one_pow,mul_one,
      Nat.add_sub_cancel]
  exact mul_zero _


theorem paid_eq (hn : F.narrow) (S : Finset I) : F.paid S = F.small S := by
  rw [paid,fair,mul_sum,small,takeSmall_eq]
  exact sum_congr rfl fun A ha => F.portion_term hn (mem_powerset.mp ha)

theorem paid_nn (S : Finset I) : 0 ≤ F.paid S :=
  mul_nonneg (by positivity) (sum_nonneg fun _ _ => F.portion_nn ..)

end Field

end QXY.Mark
