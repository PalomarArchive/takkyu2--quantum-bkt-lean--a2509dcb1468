module

public import QXY.EdgeFees
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Positive inversion and both sides of the conditional moment inequality in every degree. -/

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


namespace Link
variable (h : Link F S e u C m W G r) (hn : NextBound F u C W G r a R P p)
    (ht : Chronology F S t e)
include h hn ht

theorem point (hs : insert i A ⊆ S) (hm : A.card = m) (hi : i ∉ A)
    (hw : Supply S (insert i A) e P C w) (hφ : OnFace F S (insert i A) φ) :
    0 < Zp u (bol φ) (insert i A) ∧
    p*Zp u (bol φ) (insert i A) ≤ coeff (insert i A) (select (-u) (bol φ) (insert i A)) {i} ∧
    coeff (insert i A) (select (-u) (bol φ) (insert i A)) {i} ≤ w i*Zp u (bol φ) (insert i A) := by
  obtain ⟨f,hf,h₁,h₂,hg⟩ := h.shrink hs (subset_insert i A) hm hn.unit hn.grow hw
  have hh := normalized_side (φ:=φ) (ψ:=chooseLetter φ i) (T:=A)
    (fun _ hv => hg _ (hφ.walk hs (Subset.refl _) hi hv))
    (fun _ hq => hn.vary ht hs (Subset.refl _) hi hφ hq hf h₁ h₂ h.cap)
  have he := Reads.pos (hg _ (hφ.restrict (subset_insert i A)))
  have hl := hn.insert_lower hw (mem_insert_self ..)
  have hp := hn.pay hw (mem_insert_self ..)
  rw [conditioned_rel hi,expand_Zp φ u hi]
  refine ⟨sub_pos.mpr ((mul_lt_mul_of_pos_right hl he).trans_le hh.1),?_,?_⟩
  · linarith only [mul_le_mul_of_nonneg_left hh.2 (sub_nonneg.mpr hn.floor),
      mul_le_mul_of_nonneg_right hn.other he.le]
  linarith only [mul_le_mul_of_nonneg_left hh.1 (sub_nonneg.mpr (hw.one i)),
    mul_le_mul_of_nonneg_right hp he.le]

theorem result (hs : T ⊆ S) (hm : T.card = m+1)
    (hw : Supply S T e P C w) (hφ : OnFace F S T φ) :
    rel T u φ w p := by
  have he (i : I) (hi : i ∈ T) : 0 < Zp u (bol φ) T ∧
      p*Zp u (bol φ) T ≤ coeff T (select (-u) (bol φ) T) {i} ∧
      coeff T (select (-u) (bol φ) T) {i} ≤ w i*Zp u (bol φ) T := by
    have hv : (T.erase i).card = m := by rw [card_erase_of_mem hi,hm,Nat.add_sub_cancel]
    have hz := h.point hn ht (by rwa [insert_erase hi]) hv (notMem_erase i T)
      (by rwa [insert_erase hi]) (by rwa [insert_erase hi])
    rwa [insert_erase hi] at hz
  obtain ⟨j,hj⟩ := card_pos.mp (show 0 < T.card by omega)
  refine extend_read (he _ hj).1 (fun _ hi => (he _ hi).2) ?_
  intro i hi
  have hv : (T.erase i).card = m := by rw [card_erase_of_mem hi,hm,Nat.add_sub_cancel]
  obtain ⟨f,_,h₁,_,hg⟩ := h.shrink hs (erase_subset i T) hv hn.unit hn.grow hw
  have hz := hφ.pin hs (by rw [insert_erase hi]) (notMem_erase i T)
  exact Reads.mono (hg _ hz) (fun _ _ => h₁ _) hn.small

theorem advance (hf : Fits S.card (m+1) H P C) :
    Link F S e u C (m+1) H P p := by
  refine ⟨hf.2.1,hn.floor,hn.small.trans h.cap,?_,fun _ hs hm _ hw _ hφ =>
    h.result hn ht hs hm hw hφ⟩
  intro T hs hm
  exact supply ht.signs hs (by rwa [hm])

end Link

end QXY.Cascade
