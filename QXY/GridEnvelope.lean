module

public import QXY.GridReturn
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A summable bound independent of the grid spacing. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Weave

open QXY.Ray QXY.Rough QXY.Mark QXY.Polar QXY.Cascade QXY.Mosaic

open QXY.Ray

variable {m n : ℕ} (σ τ : State m n) (F : List (Arc n) → ℝ)

def volumeCost (n : ℕ) :=
  (∑' l, poisson Mosaic.speed l) ^ Fintype.card (TypeArc n) * Book.maximum^Fintype.card (Site n)

theorem law_cost (n d : ℕ) :
    HasSum (law (d := d) (I := TypeArc n) Mosaic.speed)
      ((∑' l, poisson Mosaic.speed l) ^ Fintype.card (TypeArc n)) := by
  have h := series_product (I := TypeArc n) (D := fun _ => Slot d)
    (w := fun _ => clock Mosaic.speed) (v := fun _ => ∑' l, poisson Mosaic.speed l)
    (fun _ => clock_series Mosaic.speed_pos.le d) (fun _ => clock_nn Mosaic.speed_pos.le)
  rw [prod_const,card_univ] at h
  exact h

theorem result_bound (hf : ∀ u, 0 ≤ F u) (hf' : ∀ u, F u ≤ 1) (d : ℕ) : |result σ τ F d| ≤ volumeCost n := by
  have hw := law_weight (I := TypeArc n) Mosaic.speed_pos.le d
  have ht := hw.test (sample_nn σ τ F hf) (sample_bound σ τ F hf')
  rw [result,abs_of_nonneg (tsum_nonneg ht.nn)]
  exact hasSum_le (fun s => mul_le_mul_of_nonneg_left (sample_bound σ τ F hf' s) (hw.nn s))
    ht.sum.hasSum ((law_cost n d).mul_right _)

end QXY.Weave
