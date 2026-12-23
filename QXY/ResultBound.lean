module

public import QXY.CalendarTest
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A grid-independent summable bound with volume fixed. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Mark

open QXY.Ray

variable {m n : ℕ} (σ τ : State m n) (F : List (Arc n) → ℝ)

def volumeCost (n : ℕ) :=
  (∑' l, poisson 3 l) ^ Fintype.card (TypeArc n) * volumeLimit^Fintype.card (Site n)

theorem law_cost (n d : ℕ) :
    HasSum (law (d := d) (I := TypeArc n) 3)
      ((∑' l, poisson 3 l) ^ Fintype.card (TypeArc n)) := by
  have h := series_product (I := TypeArc n) (D := fun _ => Slot d)
    (w := fun _ => clock 3) (v := fun _ => ∑' l, poisson 3 l)
    (fun _ => clock_series (by norm_num : (0:ℝ)≤3) d) (fun _ => clock_nn (by norm_num : (0:ℝ)≤3))
  rw [prod_const,card_univ] at h
  exact h

theorem result_bound (hf : ∀ u, 0 ≤ F u) (hf' : ∀ u, F u ≤ 1) (d : ℕ) : |result σ τ F d| ≤ volumeCost n := by
  have hw := law_weight (I := TypeArc n) (by norm_num : (0:ℝ)≤3) d
  have ht := hw.test (sample_nn σ τ F hf) (sample_bound σ τ F hf')
  rw [result,abs_of_nonneg (tsum_nonneg ht.nn)]
  exact hasSum_le (fun s => mul_le_mul_of_nonneg_left (sample_bound σ τ F hf' s) (hw.nn s))
    ht.sum.hasSum ((law_cost n d).mul_right _)

end QXY.Mark
