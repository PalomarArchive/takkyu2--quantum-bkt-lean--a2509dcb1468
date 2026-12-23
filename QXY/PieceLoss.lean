module

public import QXY.PieceMatch
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! One-sided bounds with no factor of two in front of the physical failure cost. -/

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


namespace Trusted

variable (hc : B₀.Trusted) (ht : Chronology F S t e) (hb : B₀.AtLevel F)
include hc ht hb

theorem income_share (A : Finset I) :
    (1-B₀.fee S.card) * B₀.share F S A ≤ B₀.note F A := by
  rcases lt_or_ge (B₀.fee S.card) 1 with hx|hx
  · have ha := hc.toCertified.short_enough hx
    have hm := below_stop hc.toCertified ha F
    have hp : (1-B₀.fee S.card) * B₀.multiplier F S ≤ 1 := by
      apply le_of_mul_le_mul_right _ (positive_pool hc.toCertified F S)
      rw [one_mul,mul_assoc,hm]
      exact hc.toCertified.income ht hb
    rw [share,hm,sub_self,zero_add,← mul_assoc]
    exact mul_le_of_le_one_left (B₀.note_nn ..) hp
  exact (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx)
    (share_nn hc.toCertified ..)).trans (B₀.note_nn ..)

theorem share_covers (A : Finset I) (hh : F.h ≤ 1/393)
    (ha : MeanEnds F S e (31/100)) (hz : ∀ i ∈ S, |F.atHop i S| ≤ 95/100)
    (hp : p ≤ 1) (hu : p*B₀.markup S.card ≤ 1) :
    p*B₀.note F A ≤ B₀.share F S A := by
  refine le_trans ?_ (share_floor hc.toCertified F S A)
  refine mul_le_mul_of_nonneg_right ?_ (B₀.note_nn F A)
  apply le_min (hp.trans (one_le_pow₀ (by norm_num)))
  by_cases hs : 0 ≤ p
  · rw [le_div_iff₀ (positive_pool hc.toCertified F S),hc.toCertified.pool_eq ht hb,due,
      mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg light_pos.le _)
    refine (mul_le_mul_of_nonneg_left (hc.cover_all ht hb hh ha hz) hs).trans ?_
    rw [← mul_assoc]
    exact mul_le_of_le_one_left (prod_nonneg fun _ _ => sqrt_nonneg _) hu
  exact (le_of_not_ge hs).trans (div_nonneg (due_nn ..) (B₀.pool_nn ..))

end Trusted

theorem Library.trusted (hl : Library) (r : ℝ) : (hl.use r).Trusted := by
  have hh : |min |r| (31/100)| ≤ 31/100 := by
    rw [abs_of_nonneg (le_min (abs_nonneg _) (by norm_num))]
    exact min_le_right ..
  exact (hl.has hh).choose_spec.1

end Book

end QXY.Cascade
