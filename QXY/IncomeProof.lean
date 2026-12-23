module

public import QXY.PayoutFee
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Combine the exact backward calculation with the exponential fee for the whole cell. -/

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


theorem loss (hc : R₀.TariffOK N) (b : ℕ) : 1-R₀.fee b ≤ R₀.income b 0 := by
  rcases le_or_gt b R₀.short with hb|hb
  case inr => exact le_trans (sub_nonpos.mpr (R₀.fee_full hc hb)) (money_nn _)
  have he := of_decide_eq_true (hc.loss b hb)
  have hx : (↑(unitPrice-R₀.net b 0):ℝ)*N*(100:ℝ)^b ≤ unitPrice*(139:ℝ)^b := by
    exact_mod_cast he
  have hm : 1-R₀.income b 0 ≤ (↑(unitPrice-R₀.net b 0):ℝ)/unitPrice := by
    rw [income,money,le_div_iff₀ price_pos,sub_mul,one_mul,div_mul_cancel₀ _ price_pos.ne']
    rcases le_total (R₀.net b 0) unitPrice with hg|hg
    · rw [Nat.cast_sub hg]
    exact le_trans (sub_nonpos.mpr (by exact_mod_cast hg)) (Nat.cast_nonneg _)
  rw [sub_le_comm,fee_eq]
  apply hm.trans
  rw [le_div_iff₀ (exp_pos _),div_mul_eq_mul_div,div_le_div_iff₀ price_pos (by positivity),mul_comm _ (unitPrice:ℝ)]
  exact le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (R₀.tariff_ceiling hc) (Nat.cast_nonneg _)) (by positivity)) hx

structure Certified (R₀ : Book) : Prop where
  pass : R₀.panel.Pass
  widths : R₀.panel.Checked
  index : R₀.Easy
  legal : R₀.Forward
  eraseRule : R₀.Deletion
  reverseRule : R₀.Backward
  prices : ∃ c, R₀.TariffOK c
  first : R₀.layer R₀.long 0 = unitPrice
  scope : R₀.long = R₀.short+104
  size : R₀.depth ≤ 60
  scale : R₀.short ≤ 100

namespace Certified
variable (h : B₀.Certified)
include h

theorem cap (ht : Chronology F S t e) (hb : B₀.AtLevel F) (hs : S.card ≤ B₀.long) :
    B₀.payout F S ≤ F.weight S :=
  B₀.cover h.pass h.widths h.eraseRule h.index h.legal ht hb hs

theorem amount (ht : Chronology F S t e) (hb : B₀.AtLevel F) :
    (1-B₀.fee S.card)*F.weight S ≤ B₀.payout F S := by
  obtain ⟨_,hc⟩ := h.prices
  exact (mul_le_mul_of_nonneg_right (B₀.loss hc _)
    (show 0 ≤ F.weight S from prod_nonneg fun _ _ => sqrt_nonneg _)).trans
      (B₀.payable h.pass h.widths h.index h.reverseRule ht hb)

theorem short_enough (hx : B₀.fee k₀ < 1) : k₀ ≤ B₀.short := by
  obtain ⟨_,hc⟩ := h.prices
  exact le_of_not_gt fun he => hx.not_ge (B₀.fee_full hc he)

theorem weight_floor (ht : Chronology F S t e) (hb : B₀.AtLevel F) :
    (59/100:ℝ)^S.card ≤ B₀.payout F S := by
  let v := B₀.retained B₀.long
  have hr : v 0 = 1 := by unfold v retained; rw [h.first,cash_one]
  have he : Zp (59/100) F.weight ∅ = 1 := by simp [Zp,Mark.Field.weight]
  have ht' (A : Finset I) (ha : A ∈ S.powerset) :
      0 ≤ Mark.select (59/100) (fun T => v T.card*Zp (59/100) F.weight T) S A := by
    rw [Mark.select]
    by_cases hg : A.card ≤ B₀.depth
    · exact mul_nonneg (by positivity) (mul_nonneg (B₀.ends _ _).1
        (B₀.small h.pass h.widths ht hb h.index (mem_powerset.mp ha) hg))
    simp only [show v A.card = 0 from B₀.outside _ (lt_of_not_ge hg),zero_mul,mul_zero,le_refl]
  exact le_trans (by simp [Mark.select,he,hr])
    (single_le_sum ht' (mem_powerset.mpr (empty_subset _)))

end Certified

end Book

end QXY.Cascade
