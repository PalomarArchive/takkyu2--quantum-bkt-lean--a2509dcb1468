module

public import QXY.TrioTail
public import QXY.PixelCost
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The thinning probability equals the pixel weight divided by its Poisson majorant. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Pulse

open QXY.Ray

def approx (j : ℤ) := table.curve j

def quality : ℝ := 1-1/3000000000

theorem quality_eq : quality = table.good := by
  change _ = 1-1/((3000000000:ℕ):ℝ)
  norm_num [quality]

theorem quality_bounds : 0 ≤ quality ∧ quality ≤ 1 := by norm_num [quality]

theorem upper_scan {j : ℕ} (hj : j ≤ 48) : approx j ≤ table.prefixSum j 14 := by
  rw [approx,Int.cast_natCast]
  exact table.upper correct (correct.grid j hj) (table.curve_bounds correct j).2

theorem lower_scan {j : ℕ} (hj : j ≤ 42) :
    quality*(table.prefixSum j 14 + table.term j 14) ≤ approx j := by
  rw [approx,Int.cast_natCast,quality_eq]
  exact table.lower correct (correct.grid j (by omega)) hj (table.curve_bounds correct j).1

theorem approx_eq (j : ℤ) : approx j = prism.weight j := (prism_weight _).symm

def keep (j : ℤ) := approx j / reference j

theorem approx_nn (j : ℤ) : 0 ≤ approx j := table.curve_nn _

theorem approx_nat (j : ℕ) : approx j ≤ reference j := by
  rcases le_total j 48 with hj|hj
  · exact (upper_scan hj).trans (truncated_le hj)
  rw [approx,Int.cast_natCast]
  exact (outside hj).trans (three_lower j)

theorem approx_even (j : ℤ) : approx (-j) = approx j := by rw [approx,approx,Int.cast_neg,table.curve_even]

theorem keep_nn (j : ℤ) : 0 ≤ keep j := div_nonneg (approx_nn j) (reference_pos j).le

theorem keep_even (j : ℤ) : keep (-j) = keep j := by rw [keep,keep,approx_even,reference,diff_even]

theorem keep_le (j : ℤ) : keep j ≤ 1 := by
  have he (k : ℕ) : keep k ≤ 1 := (div_le_one (reference_pos k)).mpr (approx_nat k)
  rcases show j = j.natAbs ∨ j = -(j.natAbs:ℤ) by omega with h|h
  · rw [h]; exact he _
  rw [h,keep_even]; exact he _

theorem quality_le {j : ℤ} (hj : j.natAbs ≤ 42) : quality ≤ keep j := by
  have hh : quality ≤ keep (j.natAbs:ℤ) := by
    apply (le_div_iff₀ (reference_pos _)).mpr
    exact (mul_le_mul_of_nonneg_left (reference_le _) quality_bounds.1).trans (lower_scan hj)
  rcases show j = j.natAbs ∨ j = -(j.natAbs:ℤ) by omega with h|h
  · rwa [h]
  rwa [h,keep_even]

theorem ref_keep (j : ℤ) : reference j * keep j = approx j := mul_div_cancel₀ _ (reference_pos j).ne'

end QXY.Pulse
