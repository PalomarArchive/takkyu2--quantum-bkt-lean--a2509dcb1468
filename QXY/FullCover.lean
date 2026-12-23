module

public import QXY.FarEntry
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The quadratic overrun charge covers every number of clocks. -/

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


theorem far_step (hl : R₀.long+100 ≤ k₀) (hs : 140 ≤ R₀.long) :
    R₀.markup k₀ * middle k₀ ≤ R₀.markup (k₀+1) * middle (k₀+1) := by
  have hm : middle (k₀+1) = middle k₀ * (3/10) := by
    rw [middle,middle,show k₀+1-240=k₀-240+1 by omega,pow_succ (3/10:ℝ),mul_assoc]
  rw [hm,mul_comm (middle k₀),← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (by unfold middle; positivity)
  obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le (show R₀.long ≤ k₀ by omega)
  rw [hd]
  have hh : (100:ℝ) ≤ d := by exact_mod_cast (show 100 ≤ d by omega)
  have hf : 1 ≤ factor d*(3/10) := by unfold factor; linarith
  have hp : 0 ≤ R₀.markup (R₀.long+d) := (exp_pos _).le
  linarith only [R₀.markup_growth d,mul_le_mul_of_nonneg_left hf hp]

theorem far (hc : R₀.Trusted) (hl : R₀.long+100 ≤ k₀) :
    R₀.bound k₀ ≤ R₀.markup k₀ * middle k₀ := by
  induction k₀,hl using Nat.le_induction with
  | base => exact R₀.at_junction hc
  | succ k hk ih =>
    have he := hc.large
    exact (R₀.bound_decreases (by omega) hc.toCertified).trans
      (ih.trans (R₀.far_step hk he))

theorem Trusted.cover_all (hc : B₀.Trusted) (ht : Chronology F S t e)
    (hb : B₀.AtLevel F) (hh : F.h ≤ 1/393) (ha : MeanEnds F S e (31/100))
    (hz : ∀ i ∈ S, |F.atHop i S| ≤ 95/100) :
    B₀.payout F S ≤ B₀.markup S.card * F.weight S := by
  rcases le_total S.card (B₀.long+100) with hk|hk
  · exact hc.toCertified.near ht hb hc.extra hk
  have hl := hc.large
  exact (B₀.transfer hc.toCertified ht hb (by omega) (by omega)).trans
    ((B₀.far hc hk).trans (mul_le_mul_of_nonneg_left
      (far_floor.weight ht hh ha (by omega) (fun i hi => by
        nlinarith [sq_abs (F.atHop i S),abs_nonneg (F.atHop i S),hz i hi])) (exp_pos _).le))

end Book

end QXY.Cascade
