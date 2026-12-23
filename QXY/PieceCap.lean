module

public import QXY.PieceRate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Bounds for all inputs, with the empty-mark term giving a uniform reserve at small orders. -/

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


theorem retained_le (k j : ℕ) : R₀.retained k j ≤ 4 := by
  have hl : R₀.layer k j ≤ 2^68 := by
    rw [layer]
    split
    · exact (Nat.mod_lt _ (show 0 < 1 <<< 68 by decide)).le
    exact Nat.zero_le _
  exact (money_le hl).trans (by norm_num [money,unitPrice])

variable (hc : B₀.Certified)
include hc

theorem note_le (F : Mark.Field I) (A : Finset I) : B₀.note F A ≤ (2:ℝ)^122 := by
  rw [note,paidPiece]
  rcases le_or_gt A.card B₀.depth with ha|ha
  · have hh := ha.trans hc.size
    have hp := (piece_cost F A).trans (pow_le_pow_right₀ (by norm_num) hh)
    have hs : (100/59:ℝ)^A.card ≤ 2^60 := (pow_le_pow_left₀ (by norm_num)
      (by norm_num : (100/59:ℝ) ≤ 2) _).trans (pow_le_pow_right₀ (by norm_num) hh)
    refine (mul_le_mul hs (max_le (by positivity) ((mul_le_mul_of_nonneg_left hp
      (B₀.ends _ _).1).trans (mul_le_mul_of_nonneg_right (B₀.retained_le _ _) (by positivity))))
      (le_max_left ..) (by positivity)).trans ?_
    norm_num
  rw [B₀.outside _ ha,zero_mul,max_self,mul_zero]
  positivity

theorem empty_note (F : Mark.Field I) : B₀.note F ∅ = 1 := by
  have he : Zp (59/100) F.weight ∅ = 1 := by simp [Zp,Mark.Field.weight]
  simp [note,paidPiece,he,retained,hc.first,cash_one]

theorem reserve_note (F : Mark.Field I) (S : Finset I) :
    (1/2:ℝ)^S.card ≤ B₀.pool F S := by
  have hh := single_le_sum (s:=S.powerset) (f:=B₀.note F) (fun _ _ => B₀.note_nn ..)
    (mem_powerset.mpr (empty_subset _))
  rw [empty_note hc] at hh
  exact le_mul_of_one_le_right (by positivity) hh

end Book

end QXY.Cascade
