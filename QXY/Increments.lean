module

public import QXY.FullTrace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A dominated sequence of discrete increments can be differentiated term by term. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Bose

open Filter Topology

def inc (f : ℕ → ℝ) : ℕ → ℝ
  | 0 => f 0
  | j+1 => f (j+1) - f j

variable {f g : ℕ → ℝ} {t : ℝ}

theorem inc_sum (f : ℕ → ℝ) (j : ℕ) : ∑ i ∈ range (j+1), inc f i = f j := by
  induction j with
  | zero => simp [inc]
  | succ j ih => rw [sum_range_succ,ih,inc]; ring

theorem inc_finite (hf : Monotone f) (h : 0 ≤ f 0) (ht : Tendsto f atTop (𝓝 t)) :
    Summable (inc f) := by
  have he : ∀ j, 0 ≤ inc f j := by
    rintro (_|j)
    · exact h
    exact sub_nonneg.mpr (hf (Nat.le_succ j))
  apply HasSum.summable (a := t)
  rw [hasSum_iff_tendsto_nat_of_nonneg he,tendsto_add_atTop_iff_nat 1 |>.symm]
  simpa only [Function.comp_def,inc_sum] using ht

theorem inc_limit (hs : Summable (inc f)) :
    Tendsto f atTop (𝓝 (∑' j, inc f j)) := by
  have hh := hs.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  simpa only [Function.comp_def,inc_sum] using hh

theorem inc_value (hs : Summable (inc f)) :
    limUnder atTop f = ∑' j, inc f j := (inc_limit hs).limUnder_eq

def DeltaCost (f g : ℕ → ℝ) := ∀ j, ‖inc f j‖ ≤ inc g j

theorem DeltaCost.sum (h : DeltaCost f g) (hg : Summable (inc g)) :
    Summable (inc f) := hg.of_norm_bounded h

theorem inc_deriv {F G : ℕ → ℝ → ℝ} {b : ℕ → ℝ}
    (h : ∀ j x, HasDerivAt (F j) (G j x) x)
    (hb : Summable (inc b)) (hu : ∀ x, DeltaCost (fun j => G j x) b)
    (h₀ : Summable (inc fun j => F j 0)) (x : ℝ) :
    HasDerivAt (fun z => ∑' j, inc (fun k => F k z) j)
      (∑' j, inc (fun k => G k x) j) x := by
  refine hasDerivAt_tsum hb (fun j y => ?_) (fun j y => hu y j) h₀ x
  cases j with
  | zero => exact h 0 y
  | succ j => exact (h (j+1) y).fun_sub (h j y)

end QXY.Bose
