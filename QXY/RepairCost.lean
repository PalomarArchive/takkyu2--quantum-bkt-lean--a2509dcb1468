module

public import QXY.TileRules
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Absorb each radial correction into the tangential spectral gap. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Rings

open QXY.Ray

variable {m h r n : ℕ} {x y u v : Plane} {z a b : ℝ}
variable {f g : Plane → ℝ} {L w : ℝ}

def extendAt (m : ℕ) (z w c : ℝ) (f g : Plane → ℝ) (x : Plane) :=
  if lev x < m then g x + (w-z)*c else w*f x

theorem rim_factor (h : ∀ x, m ≤ lev x → g x = z*f x) :
    series (rim m) g = z^2 * series (rim m) f := by
  rw [series,series,mul_sum]
  refine sum_congr rfl fun e he => ?_
  obtain ⟨_,h₁,h₂⟩ := in_rim.mp he
  rw [h _ h₁.ge,h _ h₂.ge,← mul_sub,mul_pow]

variable {c : ℝ}

theorem series_inner (hm : 0 < m) :
    series (edges (m-1)) (extendAt m z w c f g) = series (edges (m-1)) g := by
  unfold series
  refine sum_congr rfl fun e he => ?_
  obtain ⟨h₁,h₂⟩ := in_edges.mp he
  have hu := h₁.lower
  simp only [extendAt,ite_eq_left (show lev e.1 < m by omega),
    ite_eq_left (show lev e.2 < m by omega),add_sub_add_right_eq_sub]

theorem series_radial (hz : Pace m z w)
    (hg : ∀ x, m-1 ≤ lev x → g x = z*f x) :
    series (radial m) (extendAt m z w c f g) ≤
      series (radial m) f + (1-w^2)*pitch m^2*variance m f c := by
  rw [series,series,variance,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun e he => ?_
  obtain ⟨h₁,h₂,h₃⟩ := in_radial.mp he
  have hx := h₁.symm.range
  simp only [extendAt,ite_eq_right (show ¬lev e.1 < m by omega),ite_eq_left h₃,
    hg _ (show m-1 ≤ lev e.2 by omega)]
  convert hz.cost (f e.1-f e.2) (f e.1-c) using 2
  ring

theorem series_update (hz : Pace m z w) (hm : 0 < m) (h : Shield r (m-1) z L f g)
    (hc : pitch m ^ 2 * variance m f c ≤ series (rim m) f) :
    series (edges m) (extendAt m z w c f g) ≤ series (edges m) f := by
  have hb : 0 ≤ 1-w^2 := by nlinarith [hz.source,hz.advance,hz.below]
  have h₁ := series_radial (c:=c) hz h.rim
  have h₂ : ∀ x, m ≤ lev x → extendAt m z w c f g x = w*f x :=
    fun _ hx => ite_eq_right (not_lt.mpr hx)
  rw [split_square hm,split_square hm,series_inner hm,rim_factor h₂]
  linarith only [h₁,h.cost,mul_le_mul_of_nonneg_left hc hb]

end QXY.Rings
