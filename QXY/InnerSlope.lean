module

public import QXY.InnerCost
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A weighted Lipschitz invariant independent of the number of intermediate perimeters. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Rings

open QXY.Ray

variable {m h r n : ℕ} {x y u v : Plane} {z a b : ℝ}
variable {f g : Plane → ℝ} {L w : ℝ}

variable {c : ℝ}

theorem cross_slope (hq : InnerStep m z w) (ha : Anchor m f c) (h : Slope f L)
    (hl : 0 ≤ L) (hg : Inner r (m-1) z L f g)
    (hx : m ≤ lev x) (hy : lev y < m) (he : sep x y ≤ 1) :
    w*|blendAt m z w c f g x - blendAt m z w c f g y| ≤ 7/5*L := by
  have ht : lev x ≤ sep x y + lev y := sep_tri x y _
  have he' (b : ℝ) : w * |b| = |w*b| := by rw [abs_mul,abs_of_pos hq.pos]
  rw [he',blend_cross hq hg hx hy he]
  refine (abs_add_le ..).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg (sq_nonneg z),abs_of_nonneg (sub_nonneg.mpr hq.less.le)]
  have h₁ := mul_le_mul_of_nonneg_left (near_cost h hl he) (sq_nonneg z)
  have h₂ := mul_le_mul_of_nonneg_left (ha.diff h hl (x:=x) (by omega)) (sub_nonneg.mpr hq.less.le)
  linarith only [h₁,h₂,mul_le_mul_of_nonneg_right hq.slope hl]

theorem blend_inner (hq : InnerStep m z w) (hz : Ratio z) (hr : r < m) (hm : 6 ≤ m)
    (hf : Simple f) (hs : Slope f L) (hl : 0 ≤ L) (hg : Inner r (m-1) z L f g) :
    Inner r m w L f (blendAt m z w (axisAvg m f) f g) where
  grid x := by
    rw [blendAt]
    split
    · have hh : Ratio (w^2-z^2) := by rw [sq,sq]; exact (hq.rat.mul hq.rat).sub (hz.mul hz)
      exact ((hz.mul (hg.grid x)).add (hh.mul (axis_anchor hm hf).rat)).div hq.rat
    exact hq.rat.mul (hf x)
  rim _ h := blend_rim h
  level x hx := by
    have hh : lev (0:Plane) = 0 := sep_self _
    simp only [blendAt,ite_eq_left (hx.trans_lt hr),ite_eq_left (show lev (0:Plane)<m by omega),
      hg.level x hx]
  range a b h x hx := by
    rw [blendAt]
    split
    next he =>
      obtain ⟨h₁,h₂⟩ := hg.range a b (fun y hy => h y (by omega)) x (by omega)
      obtain ⟨h₃,h₄⟩ := (axis_anchor hm hf).inside _ _ h
      have h₅ := sub_nonneg.mpr hq.less.le
      rw [le_div_iff₀ hq.pos,div_le_iff₀ hq.pos]
      constructor <;> linarith only [mul_le_mul_of_nonneg_left h₁ hq.start,
        mul_le_mul_of_nonneg_left h₂ hq.start,mul_le_mul_of_nonneg_left h₃ h₅,
        mul_le_mul_of_nonneg_left h₄ h₅]
    exact ⟨mul_le_mul_of_nonneg_left (h _ hx).1 hq.pos.le,mul_le_mul_of_nonneg_left (h _ hx).2 hq.pos.le⟩
  slope x y h := by
    rcases lt_or_ge (lev x) m with hx|hx <;> rcases lt_or_ge (lev y) m with hy|hy
    · have he (b : ℝ) : w * |b| = |w*b| := by rw [abs_mul,abs_of_pos hq.pos]
      rw [he,blend_core hq hx hy,abs_mul,abs_of_nonneg hq.start]
      exact hg.slope x y h
    · rw [abs_sub_comm]
      exact cross_slope hq (axis_anchor hm hf) hs hl hg hy hx (by rwa [sep_symm])
    · exact cross_slope hq (axis_anchor hm hf) hs hl hg hx hy h
    rw [blend_rim hx,blend_rim hy,← mul_sub,abs_mul,abs_of_pos hq.pos,← mul_assoc,← sq]
    exact mul_le_mul (by linarith [hq.small]) (near_cost hs hl h) (abs_nonneg _) (by norm_num)
  cost := blend_cost hq hm hg hf

end QXY.Rings
