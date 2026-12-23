module

public import QXY.Calendar
public import QXY.CoinProduct
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Exact recovery after summing the two marks of every letter of a word. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Mark

open QXY.Ray

variable {m n d : ℕ} {x : Site n} {σ τ : State m n}

variable {l : ℕ} {t : Times d l}

theorem chosen_record (u : Fin l → Arc n) (χ : Fin l → Tint) (hd : l ≤ d) (x : Site n) :
    chosen x (record (coated u χ) t) = tagged (momentAt u t) univ χ x := by
  rw [chosen,recorded,filter_image,image_image,tagged]
  refine Eq.trans (image_congr (g := momentAt u t)
    (fun (i : Fin l) _ => Prod.ext (primary_time _ _ hd i) rfl)) ?_
  congr 1

theorem balance_record (σ τ : State m n) (u : Fin l → Arc n) (χ : Fin l → Tint)
    (hd : l ≤ d) (ht : Function.Injective t) :
    balanced σ τ (record (coated u χ) t) ↔ Fits σ τ (record u t) := by
  have he (x : Site n) : changeAt Prod.fst x (record (coated u χ) t) = delta x (record u t) := by
    rw [change_book,color_book u χ hd ht,← shiftBy_script,reading,List.map_map]
    rfl
  simp only [balanced,Fits,he]

theorem grid_mean (hm : Polar.Tall m) (σ τ : State m n) (u : Fin l → Arc n)
    (hd : l ≤ d) (ht : Function.Injective t) :
    ∑ χ : Fin l → Tint, measured σ τ (record (coated u χ) t) =
      4^l * normalized σ τ (reading (record u t)) := by
  rw [read_normalized,Ray.physical]
  by_cases h : Fits σ τ (record u t)
  · have hs := time_separate u hd ht
    let w := momentAt u t
    let g := fun x => raw σ τ x (inc x (univ.image w))
    have he (χ : Fin l → Tint) :
        measured σ τ (record (coated u χ) t) = ∏ x, g x (tagged w univ χ x) := by
      have hb := (balance_record σ τ u χ hd ht).mpr h
      rw [measured,bit_true hb,mul_one]
      exact prod_congr rfl fun x _ => by
        rw [total_raw hm (time_separate _ hd ht) hb,color_spot _ _ hd,chosen_record _ _ hd]
    simp only [he,bit_true h,mul_one]
    have ht' := coin_product w (moment_inj u ht) univ g
    have hg (x : Site n) : fair (inc x (univ.image w)) (g x) = path m x (record u t) (σ x).val := by
      unfold g w
      rw [raw_avg,← raw_cloud u hd,recover_path hs h]
    simp only [hg,Fintype.card_fun,Fintype.card_fin,Tint,Fintype.card_prod,Fintype.card_bool] at ht'
    norm_num at ht'
    convert ht' using 2
    congr 1
    exact Subsingleton.elim _ _
  have hb (χ) : ¬ balanced σ τ (record (coated u χ) t) :=
    mt (balance_record σ τ u χ hd ht).mp h
  simp only [measured,bit_false (hb _),bit_false h,mul_zero,sum_const_zero]

end QXY.Mark
