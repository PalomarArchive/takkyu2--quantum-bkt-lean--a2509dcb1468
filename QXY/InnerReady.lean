module

public import QXY.InnerSlope
public import QXY.InnerEnd
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Exit the inner traversal at twice the radius with an ordinary repair certificate. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Rings

open QXY.Ray

variable {m h r n : ℕ} {x y u v : Plane} {z a b : ℝ}
variable {f g : Plane → ℝ} {L w : ℝ}

def Intro (r m : ℕ) (z : ℝ) :=
  Ratio z ∧ 0 ≤ z ∧ z^2 < 2/5 ∧ innerScale r m ≤ z^2 ∧
    ∃ U, Straight U ∧ ∀ {f : Sheet} {L : ℝ}, Simple f → Slope f L → 0 ≤ L → Inner r m z L f (U f)

theorem Intro.begin (r : ℕ) : Intro r r 0 := by
  refine ⟨ration_zero,le_rfl,by norm_num,by simp [innerScale],fun _ _ => 0,?_,?_⟩
  · intro g f a
    ext x
    simp
  intro f L _ _ hl
  have hh := Shield.empty hl f r
  exact ⟨hh.grid,hh.rim,hh.level,hh.range,fun x y _ => by simp; positivity,hh.cost⟩

theorem axis_sub (m : ℕ) (f g : Sheet) (a : ℝ) :
    axisAvg m (g-a • f) = axisAvg m g-a*axisAvg m f := by
  simp only [axisAvg,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,sum_sub_distrib,← mul_sum]
  ring

theorem Intro.advance (h : Intro r (m-1) z) (hr : 5 ≤ r) (hm : r < m) (he : m ≤ 2*r) :
    ∃ y, Intro r m y := by
  obtain ⟨hz,hp,hs,ha,U,hu,hg⟩ := h
  obtain ⟨w,hw,hb⟩ := inner_next hr hm he hp hs ha
  refine ⟨w,hw.rat,hw.pos.le,hw.small,hb,fun f => blendAt m z w (axisAvg m f) f (U f),?_,?_⟩
  · intro g f a
    ext x
    simp only [blendAt,hu g f a,axis_sub,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    split <;> ring
  intro f L hf ht hl
  exact blend_inner hw hz hm (by omega) hf ht hl (hg hf ht hl)

theorem inner_traverse (hr : 5 ≤ r) (hm : r ≤ m) (he : m ≤ 2*r) :
    ∃ z, Intro r m z := by
  induction m,hm using Nat.le_induction with
  | base => exact ⟨_,Intro.begin _⟩
  | succ m h ih =>
    obtain ⟨z,hz⟩ := ih (by omega)
    exact Intro.advance (by simpa using hz : Intro r (m+1-1) z) hr (by omega) he

theorem inner_ready (hr : 5 ≤ r) :
    ∃ z, Ready r (2*r) z ∧ reserve z*(2*↑(2*r:ℕ)+1:ℝ)^3 ≤ 465/1000*(2*r+1:ℝ)^3 := by
  obtain ⟨z,hz,hp,hs,ha,U,hu,hg⟩ := inner_traverse hr (by omega : r ≤ 2*r) le_rfl
  obtain ⟨hl,hb⟩ := inner_end hr hp hs ha
  refine ⟨z,⟨hz,hp,by nlinarith,U,hu,?_⟩,hb⟩
  intro f L hf ht hL
  have H := hg hf ht hL
  refine ⟨H.grid,H.rim,H.level,H.range,?_,H.cost⟩
  intro x y h
  apply le_of_mul_le_mul_left _ (show 0 < z by nlinarith)
  linarith only [H.slope x y h,mul_le_mul_of_nonneg_right hl hL]

end QXY.Rings
