module

public import QXY.BookExcess
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! An erasure recurrence for the actual softened coefficients. -/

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


namespace Certified
variable (h : B₀.Certified) (ht : Chronology F S t e) (hb : B₀.AtLevel F)
include h ht hb

theorem shift :
    (S.card-(B₀.depth:ℝ))*B₀.payout F S ≤
      59/100*∑ i ∈ S, B₀.payout F (S.erase i) := by
  refine shift_harvest (by norm_num) (B₀.ends _) (B₀.ends _)
    (fun _ => B₀.small h.pass h.widths ht hb h.index) ?_
  intro j hj
  exact mul_le_mul_of_nonneg_right (sub_le_sub_left (by exact_mod_cast hj) _) (B₀.ends _ _).1

theorem near (he : B₀.Extension) (hl : S.card ≤ B₀.long+100) :
    B₀.payout F S ≤ B₀.markup S.card * F.weight S := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases le_or_gt S.card B₀.long with hs|hs
    · rw [B₀.markup_unit hs,one_mul]; exact h.cap ht hb hs
    have hk := h.index.1.trans h.eraseRule.stop
    have hy : 0 < (S.card:ℝ)-B₀.depth := sub_pos.mpr (by exact_mod_cast hk.trans_lt hs)
    obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le (show B₀.long ≤ S.card-1 by omega)
    have hx : S.card = B₀.long+d+1 := by omega
    have hh (i : I) (hi : i ∈ S) :
        B₀.payout F (S.erase i) ≤ B₀.markup (B₀.long+d) * F.weight (S.erase i) := by
      simpa only [card_erase_of_mem hi,hd] using ih _ (erase_ssubset hi) (ht.sub (erase_subset ..))
        ((card_le_card (erase_subset ..)).trans hl)
    have hc := B₀.extra_cost h he (by omega : d < 100)
    dsimp only at hc
    rw [← hx] at hc
    have hg : B₀.markup (B₀.long+d)*B₀.cost S.card ≤
        ((S.card:ℝ)-B₀.depth)*B₀.markup S.card := by
      have hv : 0 ≤ B₀.markup (B₀.long+d) := (exp_pos _).le
      have ha := B₀.markup_growth d
      rw [← hx] at ha
      linarith only [mul_le_mul_of_nonneg_left hc.2 hv,mul_le_mul_of_nonneg_left ha hy.le]
    apply le_of_mul_le_mul_left _ hy
    refine (h.shift ht hb).trans ((mul_le_mul_of_nonneg_left (sum_le_sum hh)
      (by norm_num : (0:ℝ) ≤ 59/100)).trans ?_)
    rw [← mul_sum,mul_left_comm]
    refine (mul_le_mul_of_nonneg_left (B₀.pays_for_drop ht h.pass hb hc.1)
      (exp_pos _).le).trans ?_
    rw [← mul_assoc,← mul_assoc]
    exact mul_le_mul_of_nonneg_right hg (prod_nonneg fun _ _ => sqrt_nonneg _)

end Certified

end Book

end QXY.Cascade
