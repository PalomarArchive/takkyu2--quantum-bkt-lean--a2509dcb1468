module

public import QXY.PieceCap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Exact Bernoulli average at arbitrary order, without thinning the marked times. -/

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


theorem share_eq (hj : j₀ ≤ k₀) :
    (1/2:ℝ)^k₀ * (100/59)^j₀ = lightRatio^k₀ * (59/100)^(k₀-j₀) := by
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le hj
  rw [Nat.add_sub_cancel_left,pow_add,pow_add lightRatio,mul_right_comm,mul_assoc (lightRatio^j₀),
    ← mul_pow,← mul_pow,show (1/2:ℝ)*(100/59)=lightRatio by norm_num [lightRatio],
    show lightRatio*(59/100)=(1/2:ℝ) by norm_num [lightRatio]]

namespace Certified
variable (hc : B₀.Certified) (ht : Chronology F S t e) (hb : B₀.AtLevel F)
include hc ht hb

theorem nonnegative (ha : A ⊆ S) : 0 ≤ B₀.paidPiece F A := by
  rw [paidPiece]
  rcases le_or_gt A.card B₀.depth with he|he
  · exact mul_nonneg (B₀.ends ..).1 (B₀.small hc.pass hc.widths ht hb hc.index ha he)
  rw [B₀.outside _ he,zero_mul]

theorem pool_eq : B₀.pool F S = lightRatio^S.card * B₀.payout F S := by
  rw [pool,fair,payout,harvest,invert,mul_sum,mul_sum]
  refine sum_congr rfl fun A ha => ?_
  have hh := mem_powerset.mp ha
  rw [note,max_eq_right (hc.nonnegative ht hb hh),← mul_assoc,share_eq (card_le_card hh),
    mul_assoc,Mark.select]
  rfl

theorem income : (1-B₀.fee S.card)*due F S ≤ B₀.pool F S := by
  rw [hc.pool_eq ht hb,due,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (hc.amount ht hb) (pow_nonneg light_pos.le _)

end Certified

end Book

end QXY.Cascade
