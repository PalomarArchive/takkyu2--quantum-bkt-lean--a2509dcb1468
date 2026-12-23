module

public import QXY.Touch
public import QXY.BasicBlock
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Maximum independent sets on even tori and the Hall condition for the remaining defects. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Polar

open QXY.Ray QXY.Rough
variable {n : ℕ} {S B : Finset (Site n)} {x y : Site n}

def NextTo (x y : Site n) := ∃ a : Arc n, src a = x ∧ dst a = y

theorem NextTo.swap (h : NextTo x y) : NextTo y x := by
  obtain ⟨a,rfl,rfl⟩ := h
  exact ⟨rev a, src_rev a,dst_rev a⟩

def shade (h : Even (side n)) (x : Site n) :=
  ZMod.castHom (even_iff_two_dvd.mp h) (ZMod 2) (x.1+x.2)

theorem NextTo.flip (h : NextTo x y) (he : Even (side n)) :
    shade he y = shade he x + 1 := by
  have ht (v : Site n) (i : Bool) : shade he (v + step i) = shade he v + 1 := by
    unfold shade
    have e : (v + step i).1 + (v + step i).2 = v.1+v.2+1 := by
      cases i <;> simp [step,add_right_comm,← add_assoc]
    rw [e,map_add,map_one]
  obtain ⟨⟨⟨v,i⟩,j⟩,rfl,rfl⟩ := h
  cases j
  · exact ht v i
  change shade he v = shade he (v + step i)+1
  rw [ht,add_assoc,show (1:ZMod 2)+1=0 by decide,add_zero]

structure Maximum (B S : Finset (Site n)) : Prop where
  sub : S ⊆ B
  independent : Sparse S
  largest : ∀ V ⊆ B, Sparse V → V.card ≤ S.card

theorem maximum_exists (B : Finset (Site n)) : ∃ S, Maximum B S := by
  let W := B.powerset.filter Sparse
  have hn : W.Nonempty := ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),by simp [Sparse]⟩⟩
  obtain ⟨S,hS,hm⟩ := W.exists_max_image Finset.card hn
  obtain ⟨h₁,h₂⟩ := mem_filter.mp hS
  exact ⟨S,mem_powerset.mp h₁,h₂,fun V hv hi => hm V (mem_filter.mpr ⟨mem_powerset.mpr hv,hi⟩)⟩

def mates (S : Finset (Site n)) (x : Site n) := S.filter (NextTo x)

theorem Maximum.hall_single (h : Maximum B S) {U : Finset ↥(B \ S)}
    (hi : Sparse (U.image Subtype.val)) :
    U.card ≤ (U.biUnion fun x => mates S x).card := by
  let T := U.biUnion fun x => mates S x
  let X := U.image Subtype.val
  have hX : X ⊆ B \ S := by
    intro x hx
    obtain ⟨u,_,rfl⟩ := mem_image.mp hx
    exact u.property
  have hx : ∀ x ∈ X, ∀ y ∈ S \ T, ¬NextTo x y := by
    intro x hx y hy hh
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
    exact (mem_sdiff.mp hy).2 (mem_biUnion.mpr
      ⟨u,hu,mem_filter.mpr ⟨(mem_sdiff.mp hy).1,hh⟩⟩)
  have hs : Sparse (X ∪ (S \ T)) := by
    intro a ha hb
    rcases mem_union.mp ha with h₁|h₁ <;> rcases mem_union.mp hb with h₂|h₂
    · exact hi a h₁ h₂
    · exact hx _ h₁ _ h₂ ⟨a,rfl,rfl⟩
    · exact hx _ h₂ _ h₁ (NextTo.swap ⟨a,rfl,rfl⟩)
    exact h.independent a (mem_sdiff.mp h₁).1 (mem_sdiff.mp h₂).1
  have hd : Disjoint X (S \ T) := disjoint_left.mpr
    fun _ hx hy => (mem_sdiff.mp (hX hx)).2 (mem_sdiff.mp hy).1
  have he := h.largest _ (union_subset (Subset.trans hX sdiff_subset)
    (Subset.trans sdiff_subset h.sub)) hs
  have hT : T ⊆ S := by
    intro z hz
    obtain ⟨u,_,hu⟩ := mem_biUnion.mp hz
    exact (mem_filter.mp hu).1
  rw [card_union_of_disjoint hd,card_sdiff_of_subset hT,show X.card = U.card from
    card_image_of_injective U Subtype.val_injective] at he
  change _ ≤ T.card
  omega

end QXY.Polar
