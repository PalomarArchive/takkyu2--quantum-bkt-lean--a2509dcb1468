module

public import QXY.PaidPieces
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Match the total exactly with a bounded multiplier. One empty-payment term suffices before the stopping time. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Cascade

open QXY.Mark QXY.Ray QXY.Polar

variable {I : Type} {S T A B : Finset I} {i j : I} {w f g e d : I → ℝ} {b : I → I → ℝ}
    {m l : ℕ} {x y z : ℝ}
variable {M u r p a v D R : ℝ} {q φ ψ : Finset I → ℝ} {F : Mark.Field I}
  {t : I → ℝ} {k : I}
open Real
variable {W G C P V H L U : ℝ}

variable {N J K D₀ m₀ k₀ : ℕ} {a₀ : ℝ}
variable {panel : Panel} {b₀ j₀ n₀ l₀ : ℕ}
namespace Book
variable {B₀ : Book} (R₀ : Book)


def multiplier (F : Mark.Field I) (S : Finset I) :=
  min ((2:ℝ)^100) (due F S / R₀.pool F S)
def share (F : Mark.Field I) (S A : Finset I) :=
  due F S - R₀.multiplier F S * R₀.pool F S + R₀.multiplier F S * R₀.note F A

theorem multi_nn (F : Mark.Field I) (S : Finset I) :
    0 ≤ R₀.multiplier F S :=
  le_min (by positivity) (div_nonneg (due_nn ..) (R₀.pool_nn ..))

theorem share_eq_due (F : Mark.Field I) (S : Finset I) :
    fair S (R₀.share F S) = due F S := by
  unfold share
  rw [fair_add,fair_const,fair_scalar]
  exact sub_add_cancel ..

variable (hc : B₀.Certified)
include hc

theorem positive_pool (F : Mark.Field I) (S : Finset I) : 0 < B₀.pool F S :=
  lt_of_lt_of_le (by positivity) (reserve_note hc F S)

theorem funded (F : Mark.Field I) (S : Finset I) :
    B₀.multiplier F S * B₀.pool F S ≤ due F S :=
  (le_div_iff₀ (positive_pool hc F S)).mp (min_le_right ..)

theorem below_stop (hs : S.card ≤ B₀.short) (F : Mark.Field I) :
    B₀.multiplier F S * B₀.pool F S = due F S := by
  have hh := hs.trans hc.scale
  have hp := positive_pool hc F S
  have he : due F S ≤ 2^100 * B₀.pool F S := by
    have h₁ : (1/2:ℝ)^100 ≤ B₀.pool F S :=
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) hh).trans (reserve_note hc F S)
    exact (due_le F S).trans ((show (1:ℝ) ≤ 2^100*(1/2)^100 by norm_num).trans
      (mul_le_mul_of_nonneg_left h₁ (by positivity)))
  rw [multiplier,min_eq_right ((div_le_iff₀ hp).mpr he),div_mul_cancel₀ _ hp.ne']

theorem share_floor (F : Mark.Field I) (S A : Finset I) :
    B₀.multiplier F S * B₀.note F A ≤ B₀.share F S A :=
  le_add_of_nonneg_left (sub_nonneg.mpr (funded hc F S))

theorem share_nn (F : Mark.Field I) (S A : Finset I) :
    0 ≤ B₀.share F S A :=
  (mul_nonneg (B₀.multi_nn ..) (B₀.note_nn ..)).trans (share_floor hc F S A)

def maximum : ℝ := 1+2^222

theorem share_bound (F : Mark.Field I) (S A : Finset I) :
    B₀.share F S A ≤ maximum := by
  unfold share maximum
  refine add_le_add ((sub_le_self _ (mul_nonneg (B₀.multi_nn ..)
    (B₀.pool_nn ..))).trans (due_le ..)) ?_
  exact (mul_le_mul (min_le_left ..) (note_le hc F A) (B₀.note_nn ..)
    (by positivity : (0:ℝ) ≤ 2^100)).trans (by norm_num)

end Book

end QXY.Cascade
