module

public import QXY.PairSum
public import QXY.CenteredField
public import QXY.LogRates
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A two-sided logarithmic fee for insertion on a clock face, using chronological cancellation. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Polar

open QXY.Mark QXY.Ray
variable {I : Type} {S T A B : Finset I} {i j k : I} {F : Mark.Field I}
variable {a b c x y z R D W : ℝ} {f g w : Finset I → ℝ}


def debit (a R : ℝ) := 2*riseRate a*R + curvature a/2*R^2 + excessSlope a R * (4/3*R)
def credit (a R : ℝ) := 2*riseRate a*R + (3/2)*curvature a*R^2 + excessSlope a R * (4/3*R)

theorem insertion_cost (hy : 1 ≤ y) (hd : Disjoint S B) (hi : i ∉ S ∪ B)
    (ho : Ordered F (insert i (S ∪ B))) (h : (S.card*y+B.card+1:ℝ)*F.h ≤ R)
    (hc : |F.c| ≤ a) (hu : a+R < 1) :
    Inspected S y (logAmp F.c - debit a R) (logAmp F.c + credit a R)
      (fun A => deltaOn F.logValue i (A ∪ B)) := by
  have hR : 0 ≤ R := by
    have hp : 0 ≤ y := by linarith
    exact (mul_nonneg (by positivity) F.nn).trans h
  have hu' : a < 1 := by linarith
  have hv := hc.trans_lt hu'
  have h₁ := rate_mono (abs_nonneg _) hc hu'
  rw [show riseRate |F.c| = |riseRate F.c| from (coeff_abs hv 0).symm] at h₁
  have h₂ := curved_mono (abs_nonneg _) hc hu'
  have h₃ := excess_mono (abs_nonneg _) hc hR hu
  have h₄ : 0 ≤ curvature F.c := by
    rw [curved_abs hv]; exact coeff_pos (abs_nonneg _) hv _
  rw [← curved_abs hv] at h₂
  have hs := ((scatter_bound hy hd hi h).scale (riseRate F.c)).inspected
  have hq := inspected_scale (quad_range hy hd hi ho h) (div_nonneg h₄ (by norm_num : (0:ℝ) ≤ 2))
  have ht := (third_expense hy hd hi (by linarith) h).inspected
  have hl := inspected_sub (inspected_sub (inspected_sub (inspected_const S y (logAmp F.c)) hs) hq) ht
  have hm := mul_le_mul_of_nonneg_right h₁ hR
  have hn := mul_le_mul_of_nonneg_right h₂ (sq_nonneg R)
  have hp := mul_le_mul_of_nonneg_right h₃ hR
  refine (hl.relax ?_ ?_).congr ?_
  · unfold debit; linarith only [hm,hn,hp]
  · unfold credit; linarith only [hm,hn,hp]
  exact fun A ha => (delta_poly F (fun h' => hi (union_subset_union ha (Subset.refl B) h'))).symm

end QXY.Polar
