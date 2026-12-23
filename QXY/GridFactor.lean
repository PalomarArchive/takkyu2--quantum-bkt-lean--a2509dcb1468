module

public import QXY.IncidentSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Average over all four colours per jump on an injective clock grid. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Weave

open QXY.Ray QXY.Rough QXY.Mark QXY.Polar QXY.Cascade QXY.Mosaic

open QXY.Ray

variable {m n d : ℕ} {x : Site n} {σ τ : State m n}

variable {l : ℕ} {t : Times d l}


def factor : ℝ := 4*Book.lightRatio^2

theorem corrected : Mosaic.speed * factor = 61/10 := by
  norm_num [factor,Book.lightRatio,Mosaic.speed]

theorem grid_mean (hm : Size m) (σ τ : State m n) (u : Fin l → Arc n)
    (hd : l ≤ d) (ht : Function.Injective t) :
    ∑ χ : Fin l → Tint, measured σ τ (record (coated u χ) t) =
      factor^l * normalized σ τ (reading (record u t)) := by
  rw [read_normalized,Ray.physical]
  by_cases h : Fits σ τ (record u t)
  · have hs := time_separate u hd ht
    let w := momentAt u t
    let g := fun x => award σ τ x (inc x (univ.image w))
    have he (χ : Fin l → Tint) :
        measured σ τ (record (coated u χ) t) = ∏ x, g x (Mark.tagged w univ χ x) := by
      have hb := (balance_record σ τ u χ hd ht).mpr h
      rw [measured,bit_true hb,mul_one]
      exact prod_congr rfl fun x _ => by
        rw [combined_eq _ _ _ _ hm (time_separate _ hd ht) hb,color_spot _ _ hd,chosen_record _ _ hd]
    simp only [he,bit_true h,mul_one]
    have ht' := coin_product w (moment_inj u ht) univ g
    have hg (x : Site n) : fair (inc x (univ.image w)) (g x) =
        Book.lightRatio^(inc x (univ.image w)).card * path m x (record u t) (σ x).val := by
      unfold g w
      rw [award_avg,← raw_cloud u hd,recover_path hs h]
    simp only [hg,Fintype.card_fun,Fintype.card_fin,Tint,Fintype.card_prod,Fintype.card_bool] at ht'
    norm_num at ht'
    rw [prod_mul_distrib,show (∏ x, Book.lightRatio^(inc x (univ.image w)).card) =
      (Book.lightRatio^2)^l from ratio_prod u ht,← mul_assoc,← mul_pow] at ht'
    convert ht' using 2
    congr 1
    exact Subsingleton.elim _ _
    rfl
  have hb (χ) : ¬ balanced σ τ (record (coated u χ) t) :=
    mt (balance_record σ τ u χ hd ht).mp h
  simp only [measured,bit_false (hb _),bit_false h,mul_zero,sum_const_zero]

end QXY.Weave
