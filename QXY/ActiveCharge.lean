module

public import QXY.SkewMass
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Complete the square in the imbalance, charging only the number of fixed letters. -/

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


def extra (C H P : ℝ) := C * P^2 / (4 * (2-C*H))

theorem skew_bound (hc : 0 ≤ C) (ht : C*H < 2) (hv : |U| ≤ P) (V : ℝ) :
    H - C/2 * V*(V-U) + (C/2*V)^2 * H ≤ H+extra C H P := by
  have hp : 0 < 2-C*H := by linarith
  have h₁ : U^2 ≤ P^2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hv _
  rw [extra,← sub_le_iff_le_add',le_div_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left h₁ hc,mul_nonneg hc (sq_nonneg ((2-C*H)*V-U))]

theorem fixed_size (ht : T ⊆ S) (hw : ∀ i ∉ T, w i = 1) :
    ∑ j ∈ S \ T, w j = (S.card:ℝ)-T.card := by
  rw [sum_congr rfl (g:=fun _ => 1) (fun _ hj => hw _ (mem_sdiff.mp hj).2),
    sum_const,nsmul_eq_mul,mul_one,card_sdiff_of_subset ht,Nat.cast_sub (card_le_card ht)]

theorem active_size (ht : T ⊆ S) (hw : ∀ i ∉ T, w i = 1) :
    ∑ j ∈ T, w j = (∑ j ∈ S, w j)-((S.card:ℝ)-T.card) := by
  have h := sum_sdiff ht (f:=w)
  rw [fixed_size ht hw] at h
  linarith only [h]

theorem adjusted_total (T : Finset I) (e w : I → ℝ) (C V : ℝ) :
    ∑ j ∈ T, w j*adjustment C V (e j) =
      (∑ j ∈ T, w j)-C/2 * V*signed T e w+(C/2*V)^2*(∑ j ∈ T, w j) := by
  rw [signed,mul_sum,mul_sum,← sum_sub_distrib,← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by rw [adjustment]; ring

theorem total_cost (ht : T ⊆ S) (hs : Signs e S)
    (hh : available S T e W G C w) (hl : ∑ j ∈ S, w j = W)
    (hg : 0 ≤ G) (hc : 0 ≤ C) (hb : C*W < 2) :
    W-S.card ≤ G*exp (C/2*W)*(W-((S.card:ℝ)-T.card)+extra C
      (W-((S.card:ℝ)-T.card)) ((S.card:ℝ)-T.card)) := by
  obtain ⟨_,h₁,h₂,h₃⟩ := hh
  have he : C*(∑ j ∈ S, w j) ≤ 2 := by rw [hl]; exact hb.le
  have hv := sum_le_sum (s:=T) fun j hj =>
    (h₃ j hj).trans (exp_charge hs h₁ (ht hj) hg hc he)
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one,← mul_sum,adjusted_total,
    active_size ht h₂,hl] at hv
  have hw : |signed (S \ T) e w| ≤ (S.card:ℝ)-T.card :=
    (signed_cap (hs.restrict sdiff_subset) h₁).trans_eq (fixed_size ht h₂)
  have ha : signed T e w = signed S e w - signed (S \ T) e w := by
    unfold signed
    linarith only [sum_sdiff ht (f:=fun j => w j * e j)]
  have hx : C*(W-((S.card:ℝ)-T.card)) < 2 := by
    have h₀ : (T.card:ℝ) ≤ S.card := by exact_mod_cast card_le_card ht
    linarith only [mul_nonneg hc (sub_nonneg.mpr h₀),hb]
  rw [ha] at hv
  have hz := mul_le_mul_of_nonneg_left (skew_bound hc hx hw (signed S e w))
    (show 0 ≤ G * exp (C/2 * W) by positivity)
  linarith only [hv,hz]

end QXY.Cascade
