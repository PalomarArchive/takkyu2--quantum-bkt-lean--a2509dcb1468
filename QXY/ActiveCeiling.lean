module

public import QXY.CurveCeiling
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Integrate the order-independent estimate through every point of the face. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Cascade

open QXY.Mark QXY.Ray QXY.Polar

variable {I : Type} {S T A B : Finset I} {i j : I} {w f g e d : I → ℝ} {b : I → I → ℝ}
    {m l : ℕ} {x y z : ℝ}
variable {M u r p a v D R : ℝ} {q φ ψ : Finset I → ℝ} {F : Mark.Field I}
  {t : I → ℝ} {k : I}
open Real
variable {W G C P V H L U : ℝ}


def topBill (a H W P : ℝ) :=
  ceilingCharge a H (W-1) P + remainderPrice a (H*W)

theorem Reads.delta_ceiling (h : Reads T q w 1 1) (hw : ∀ j, 1 ≤ w j)
    (ht : Chronology F S t e) (hs : insert i T ∪ B ⊆ S)
    (hi : i ∉ T ∪ B) (hW : ∑ j ∈ S, w j ≤ W) (hH : F.h ≤ H)
    (h₁ : 0 ≤ F.c) (hc : |F.c| ≤ a) (ha : a+H*W < 1) :
    avg T.powerset q (fun A => deltaOn F.logValue i (A ∪ B)) ≤
      logAmp F.c + topBill a H W (T ∪ B).card := by
  have hn : 0 ≤ ∑ j ∈ S, w j := sum_nonneg fun j _ => zero_le_one.trans (hw j)
  have hR := mul_le_mul hH hW hn (F.nn.trans hH)
  have H' := h.slice hw ht hs hi hR
  have h₃ := H'.higher_bound hc ha
  rw [mul_one,abs_le] at h₃
  rw [insert_union] at hs
  have hv := (retained_room hi hs hw).trans hW
  have h₂ := (h.window hw B zero_le_one one_le_two).ceiling ht H'.site hi
    (insert_subset_iff.mp hs).2 (le_sub_iff_add_le.mpr hv) hH h₁ hc (by linarith [H'.width])
  have he : ∑ j ∈ T ∪ B, lowWt B 1 j = ((T ∪ B).card:ℝ) := by simp [lowWt]
  rw [he] at h₂
  rw [h.log_delta F hi,topBill]
  linarith only [h₂,h₃]

def pinned (F : Mark.Field I) (B : Finset I) (A : Finset I) := F.logValue (A ∪ B)

theorem pinned_add (F : Mark.Field I) (B : Finset I) (i : I) :
    pinned F (insert i B) = chooseLetter (pinned F B) i := by
  ext; simp [pinned,chooseLetter,union_insert,insert_union]

theorem Link.upper (h : Link F S e u C m W G 1)
    (ht : Chronology F S t e) (hs : insert i T ∪ B ⊆ S) (hm : T.card = m)
    (hd : Disjoint T B) (hi : i ∉ T ∪ B) (hH : F.h ≤ H)
    (h₁ : 0 ≤ F.c) (hc : |F.c| ≤ a) (ha : a+H*W < 1) :
    Zp u (bol (pinned F (insert i B))) T ≤
      exp (logAmp F.c + topBill a H W (T ∪ B).card)*Zp u (bol (pinned F B)) T := by
  have hh := (union_subset_iff.mp hs).1
  have hv := (union_subset_iff.mp hs).2
  have hi' := fun he => hi (mem_union_left _ he)
  have hφ : OnFace F S (insert i T) (pinned F B) :=
    OnFace.fixed hv (disjoint_insert_left.mpr ⟨fun he => hi (mem_union_right _ he),hd⟩)
  obtain ⟨w,hw,_,hW,hg⟩ := h.small ((subset_insert ..).trans hh) hm
  rw [pinned_add]
  have hz : F.h * ∑ j ∈ S, w j ≤ H*W := mul_le_mul hH hW
    (sum_nonneg fun j _ => zero_le_one.trans (hw j)) (F.nn.trans hH)
  refine (normalized_side (L:=logAmp F.c-errorBase a (H*W)-
      2*riseRate a*F.h*(∑ j ∈ opposite S e i, w j))
    (fun _ hq => hg _ (hφ.walk hh (Subset.refl _) hi' hq)) ?_).2
  intro q hq
  refine ⟨(hφ.varying zero_le_one one_le_two ht hq hw hh (Subset.refl _) hi' hz hc ha).1,?_⟩
  simpa only [chooseLetter,pinned,insert_union,deltaOn] using
    hq.delta_ceiling hw ht hs hi hW hH h₁ hc ha

end QXY.Cascade
