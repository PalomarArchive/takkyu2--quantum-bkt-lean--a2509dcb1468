module

public import QXY.MeterRows
public import QXY.Proportional
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The payment depends on a pair of endpoint states and on the chosen times only. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Polar

open QXY.Mark QXY.Ray

namespace Exposure
variable {I : Type} {F : Mark.Field I} {S T A : Finset I} {E : Exposure}

def note (E : Exposure) (F : Mark.Field I) (A : Finset I) :=
  if E.H.Box F.weight then 2^A.card*(E.P.weight A.card*Zp (1/2) F.weight A) else 0

def mean (E : Exposure) (F : Mark.Field I) (S : Finset I) := fair S (E.note F)

theorem note_nn (E : Exposure) (F : Mark.Field I) (A : Finset I) :
    0 ≤ E.note F A := by
  rw [note,← E.halve]
  split
  next h =>
    rcases le_or_gt A.card E.P.K with ha|ha
    · exact mul_nonneg (by positivity) (mul_nonneg (E.P.complete _).1 (h.easy ha))
    rw [(E.P.complete _).2 ha,zero_mul,mul_zero]
  exact le_rfl

theorem note_bound (E : Exposure) (F : Mark.Field I) (A : Finset I) :
    E.note F A ≤ (2:ℝ)^160 := by
  rw [note,← E.halve]
  split
  next h =>
    rcases le_or_gt A.card E.P.K with ha|ha
    · have he := mul_le_mul_of_nonneg_right
        (show (A.card:ℝ) ≤ E.P.K by exact_mod_cast ha)
        (zero_le_two.trans E.P.slope)
      have ht := (FaceBound.cap h (by linarith [E.P.slope]) E.H.value (S:=A)
        (by linarith only [E.P.basic,E.P.slope,he])).2
      rw [Mark.Field.weight,prod_empty,mul_one] at ht
      refine (mul_le_of_le_one_right (by positivity) ?_).trans
        (pow_le_pow_right₀ (by norm_num) (ha.trans E.size))
      exact (mul_le_of_le_one_left (h.easy ha) (E.P.le _)).trans
        (ht.trans (pow_le_one₀ E.H.value E.top))
    rw [(E.P.complete _).2 ha,zero_mul,mul_zero]
    positivity
  positivity

theorem note_sum (h : E.H.Box F.weight) (ht : T ⊆ S) :
    (1/2:ℝ)^S.card * E.note F T =
      E.P.weight T.card * Mark.select E.H.u (Zp E.H.u F.weight) S T := by
  rw [note,ite_eq_left h,Mark.select,E.halve,← mul_assoc,
    show S.card = S.card-T.card+T.card from (Nat.sub_add_cancel (card_le_card ht)).symm,pow_add,
    mul_assoc _ _ ((2:ℝ)^T.card),← mul_pow,show (1/2:ℝ)*2=1 by norm_num,
    one_pow,mul_one,Nat.add_sub_cancel]
  ring

theorem mean_eq (h : E.H.Box F.weight) (S : Finset I) : E.mean F S = E.H.cut F S := by
  rw [mean,fair,mul_sum,Fund.cut,harvest_eq]
  exact sum_congr rfl fun _ ha => note_sum h (mem_powerset.mp ha)

theorem mean_nn (E : Exposure) (F : Mark.Field I) (S : Finset I) : 0 ≤ E.mean F S :=
  mul_nonneg (by positivity) (sum_nonneg fun _ _ => note_nn ..)

def matchFactor (E : Exposure) (F : Mark.Field I) (S : Finset I) :=
  fraction (F.weight S) (E.mean F S)

theorem factor_nn (E : Exposure) (F : Mark.Field I) (S : Finset I) : 0 ≤ E.matchFactor F S :=
  fraction_nn (F.nonnegative _) _

set_option exponentiation.threshold 400 in
theorem factor_cap (E : Exposure) (F : Mark.Field I) (S T : Finset I) :
    E.matchFactor F S * E.note F T ≤ (3/2:ℝ)^800 := by
  refine le_trans (mul_le_mul (fraction_bound _ _) (note_bound E F T) (note_nn ..) (by norm_num)) ?_
  refine le_trans (b:=(3/2:ℝ)^322) (by norm_num) (pow_le_pow_right₀ (by norm_num) (by decide))

end Exposure

end QXY.Polar
