module

public import QXY.InnerBudget
public import QXY.ShieldStep
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Update a linear repair, spending only the part of the interior energy left unused. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Rings

open QXY.Ray

variable {m h r n : ℕ} {x y u v : Plane} {z a b : ℝ}
variable {f g : Plane → ℝ} {L w : ℝ}

variable {c : ℝ}

structure Inner (r m : ℕ) (z L : ℝ) (f g : Sheet) : Prop where
  grid : Simple g
  rim : ∀ x, m ≤ lev x → g x = z*f x
  level : ∀ x, lev x ≤ r → g x = g 0
  range : ∀ a b, Between m f a b → Between m g (z*a) (z*b)
  slope : ∀ x y, sep x y ≤ 1 → z*|g x-g y| ≤ 7/5*L
  cost : series (edges m) g ≤ series (edges m) f

def blendAt (m : ℕ) (z w c : ℝ) (f g : Sheet) (x : Plane) :=
  if lev x < m then (z*g x+(w^2-z^2)*c)/w else w*f x

theorem blend_rim (hx : m ≤ lev x) : blendAt m z w c f g x = w*f x :=
  ite_eq_right (not_lt.mpr hx)

theorem blend_cross (hs : InnerStep m z w) (hg : Inner r (m-1) z L f g)
    (hx : m ≤ lev x) (hy : lev y < m) (hn : sep x y ≤ 1) :
    w*(blendAt m z w c f g x - blendAt m z w c f g y) =
    z^2*(f x-f y)+(w^2-z^2)*(f x-c) := by
  have ht : lev x ≤ sep x y + lev y := sep_tri x y _
  rw [blend_rim hx,blendAt,ite_eq_left hy,hg.rim _ (by omega),mul_sub,
    mul_div_cancel₀ _ hs.pos.ne']
  ring

theorem blend_core (hs : InnerStep m z w) (hx : lev x < m) (hy : lev y < m) :
    w*(blendAt m z w c f g x - blendAt m z w c f g y) = z*(g x - g y) := by
  rw [blendAt,blendAt,ite_eq_left hx,ite_eq_left hy,← sub_div,mul_div_cancel₀ _ hs.pos.ne']
  ring

theorem blend_core_cost (hs : InnerStep m z w) :
    w^2*series (edges (m-1)) (blendAt m z w c f g) = z^2*series (edges (m-1)) g := by
  have hm : 0 < m := by
    by_contra! h
    have hh := hs.bound
    rw [show m = 0 by omega,share] at hh
    norm_num at hh
    linarith [hs.less]
  rw [series,series,mul_sum,mul_sum]
  refine sum_congr rfl fun e he => ?_
  obtain ⟨ha,hb⟩ := in_edges.mp he
  have hc := ha.lower.trans hb
  rw [← mul_pow,← mul_pow,blend_core hs (by omega) (by omega)]

theorem blend_radial (hs : InnerStep m z w) (hg : Inner r (m-1) z L f g) :
    w^2*series (radial m) (blendAt m z w c f g) ≤ z^2*series (radial m) f +
      (share m*(w^2-z^2)+pitch m^2*(w^2*(1-w^2)))*variance m f c := by
  rw [series,series,variance,mul_sum,mul_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun e he => ?_
  obtain ⟨ha,hb,hc⟩ := in_radial.mp he
  rw [← mul_pow,blend_cross hs hg hb.ge hc ha.step]
  exact hs.cost _ _

theorem blend_cost (hs : InnerStep m z w) (hm : 6 ≤ m) (hg : Inner r (m-1) z L f g)
    (hf : Simple f) :
    series (edges m) (blendAt m z w (axisAvg m f) f g) ≤ series (edges m) f := by
  have hu := (axis_anchor hm hf).price
  have hv := axis_budget hm f
  have h₀ : 0 < m := by omega
  have hr : ∀ x, m ≤ lev x → blendAt m z w (axisAvg m f) f g x = w*f x :=
    fun _ h => blend_rim h
  rw [split_square h₀,split_square h₀,rim_factor hr]
  apply le_of_mul_le_mul_left _ (pow_pos hs.pos 2)
  rw [mul_add,mul_add,blend_core_cost hs]
  have hn : 0 ≤ w^2*(1-w^2) := mul_nonneg (sq_nonneg _) (by linarith [hs.small])
  linarith only [blend_radial (c:=axisAvg m f) hs hg,mul_le_mul_of_nonneg_left hu hn,
    mul_le_mul_of_nonneg_left hv (sub_nonneg.mpr hs.less.le),
    mul_le_mul_of_nonneg_left hg.cost (sq_nonneg z)]

end QXY.Rings
