module

public import QXY.CertifiedWidth
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The last sign only requires positivity. There is no need to construct its new supply. -/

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

variable {N J K D₀ m₀ k₀ : ℕ} {a₀ : ℝ}

def stopFee (a H W : ℝ) := errorBase a (H*W) + marginal a H*(W-1)

structure FinalStep (N m : ℕ) (a H u W : ℝ) : Prop where
  proof : Ladder N a H u m W
  short : a+H*W < 1
  ok : u*exp (stopFee a H W) < exp (logAmp a)

theorem Link.lower (h : Link F S e u C m W G 1)
    (ht : Chronology F S t e) (hs : insert i T ∪ B ⊆ S) (hm : T.card = m)
    (hd : Disjoint T B) (hi : i ∉ T ∪ B) (he : Cell a₀ a H u)
    (hb : Belongs F a₀ a H) (ha : a+H*W < 1) :
    exp (logAmp F.c - stopFee a H W) * Zp u (bol (pinned F B)) T ≤
      Zp u (bol (pinned F (insert i B))) T := by
  have hh := (union_subset_iff.mp hs).1
  have hv := (union_subset_iff.mp hs).2
  have hi' := fun ht => hi (mem_union_left _ ht)
  have hφ : OnFace F S (insert i T) (pinned F B) :=
    OnFace.fixed hv (disjoint_insert_left.mpr ⟨fun h' => hi (mem_union_right _ h'),hd⟩)
  obtain ⟨w,hw,_,hW,hg⟩ := h.small ((subset_insert ..).trans hh) hm
  rw [pinned_add]
  have hz : F.h * ∑ j ∈ S, w j ≤ H*W := mul_le_mul hb.mesh hW
    (sum_nonneg fun j _ => zero_le_one.trans (hw j)) he.pitch
  have ho : (∑ j ∈ opposite S e i, w j) ≤ W-1 := by
    have ht : i ∉ opposite S e i := by simp [opposite]
    exact le_sub_iff_add_le.mpr ((retained_room ht (insert_subset
      (hh (mem_insert_self ..)) (opp_sub ..)) hw).trans hW)
  refine (normalized_side (U:=logAmp F.c + errorTop a (H*W))
    (fun _ hq => hg _ (hφ.walk hh (Subset.refl _) hi' hq)) ?_).1
  intro q hq
  obtain ⟨hl,hr⟩ := hφ.varying zero_le_one one_le_two ht hq hw hh
    (Subset.refl _) hi' hz (hb.abs he) ha
  have hn : 0 ≤ 2*riseRate a := mul_nonneg (by norm_num) (coeff_pos he.nn he.ceiling _)
  have hp := mul_le_mul (mul_le_mul_of_nonneg_left hb.mesh hn) ho
    (sum_nonneg fun j _ => zero_le_one.trans (hw j)) (mul_nonneg hn he.pitch)
  exact ⟨le_trans (by rw [stopFee,marginal]; linarith only [hp]) hl,hr⟩

theorem FinalStep.room (p : FinalStep N m a H u W) (h : Cell a₀ a H u) :
    a+H*N < 1 :=
  lt_of_le_of_lt (add_le_add le_rfl (mul_le_mul_of_nonneg_left p.proof.width h.pitch)) p.short

theorem FinalStep.last (p : FinalStep N m a H u W) (h : Cell a₀ a H u)
    (hb : Belongs F a₀ a H) (ht : Chronology F S t e) (hs : S.card = N)
    (hd : Disjoint T B) (hh : insert i T ∪ B ⊆ S) (hm : T.card = m)
    (hi : i ∉ T ∪ B) : 0 ≤ face u F.weight (insert i T) B := by
  obtain ⟨_,hl,_⟩ := p.proof.checked h hb ht hs
  have he := h.range hb (S:=S) (by rw [hs]) (p.room h)
  have ht' : T ∪ B ⊆ S := (union_subset_union (subset_insert ..) (Subset.refl _)).trans hh
  have hp := p.proof.face_pos h hb ht hs hd ht' hm (p.room h)
  have hg : u ≤ exp (logAmp F.c - stopFee a H W) := by
    rw [exp_sub,le_div_iff₀ (exp_pos _)]
    exact p.ok.le.trans (amp_order (h.base.trans hb.center) hb.upper h.ceiling)
  have hx := hl.lower ht hh hm hd hi h hb p.short
  rw [pinned_eq ht' he] at hp
  rw [pinned_eq hh he,expand_Zp _ _ (fun ha => hi (mem_union_left _ ha)),← pinned_add]
  exact sub_nonneg.mpr ((mul_le_mul_of_nonneg_right hg hp.le).trans hx)

end QXY.Cascade
