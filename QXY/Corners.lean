module

public import QXY.DimerMatch
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Cover all deleted sites by radius-one dual blocks. Each block has one of three possible independent witnesses. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Polar

open QXY.Ray QXY.Rough
variable {n : ℕ} {S B T : Finset (Site n)} {x y : Site n}

def corner (x : Site n) (i : Option Bool) := x + i.elim 0 step
def Reaches (x y : Site n) := ∃ i, corner x i = y
theorem reaches_self (x : Site n) : Reaches x x := ⟨none,add_zero x⟩

theorem NextTo.fits (h : NextTo x y) : ∃ z, Reaches z x ∧ Reaches z y := by
  obtain ⟨⟨⟨v,i⟩,b⟩,rfl,rfl⟩ := h
  cases b
  · exact ⟨v,reaches_self _,some i,rfl⟩
  exact ⟨v,⟨some i,rfl⟩,reaches_self _⟩

structure Covers (B T : Finset (Site n)) : Prop where
  cover : ∀ x ∈ B, ∃ z ∈ T, Reaches z x
  mark : ∃ S ⊆ B, Sparse S ∧ ∃ f : Site n → Site n, T = S.image f ∧ ∀ x ∈ S, Reaches (f x) x

theorem cover_exists (he : Even (side n)) (B : Finset (Site n)) :
    ∃ T, Covers B T := by
  obtain ⟨S,h⟩ := maximum_exists B
  obtain ⟨g,hi,hg⟩ := h.matching he
  have hx (x : Site n) : ∃ c, Reaches c x ∧ ∀ y, g y = x → Reaches c y.val := by
    by_cases ht : ∃ y, g y = x
    · obtain ⟨y,rfl⟩ := ht
      obtain ⟨c,h₁,h₂⟩ := (mem_filter.mp (hg y)).2.fits
      exact ⟨c,h₂,fun z hz => hi hz ▸ h₁⟩
    exact ⟨x,reaches_self _,fun y hy => False.elim (ht ⟨y,hy⟩)⟩
  choose f hf hf' using hx
  refine ⟨S.image f,?_,S,h.sub,h.independent,f,rfl,fun x _ => hf x⟩
  intro x hx
  by_cases h' : x ∈ S
  · exact ⟨f x,mem_image_of_mem f h',hf x⟩
  let y : ↥(B \ S) := ⟨x,mem_sdiff.mpr ⟨hx,h'⟩⟩
  exact ⟨f (g y),mem_image_of_mem f (mem_filter.mp (hg y)).1,hf' _ y rfl⟩

def centers (he : Even (side n)) (B : Finset (Site n)) :=
  Classical.choose (cover_exists he B)
theorem center_spec (he : Even (side n)) (B : Finset (Site n)) :
    Covers B (centers he B) := Classical.choose_spec (cover_exists he B)

theorem Covers.trace (h : Covers B T) {V : Finset (Site n)} (hv : V ⊆ T) :
    ∃ i : ↥V → Option Bool, let X := V.attach.image fun x => corner x.val (i x)
                            Sparse X ∧ X.card = V.card ∧ X ⊆ B := by
  obtain ⟨S,hs,hh,f,rfl,hf⟩ := h.mark
  have he (x : ↥V) : ∃ i, corner x.val i ∈ S ∧ f (corner x.val i) = x.val := by
    obtain ⟨y,hy,he⟩ := mem_image.mp (hv x.property)
    obtain ⟨i,hi⟩ := hf y hy
    rw [he] at hi
    exact ⟨i,by rw [hi]; exact hy,by rw [hi]; exact he⟩
  choose i hi hi' using he
  let w := fun x : ↥V => corner x.val (i x)
  have hw : V.attach.image w ⊆ S := by
    intro y hy
    obtain ⟨x,_,rfl⟩ := mem_image.mp hy
    exact hi x
  have hin : Function.Injective w := fun x y h =>
    Subtype.ext (((hi' x).symm.trans (congrArg f h)).trans (hi' y))
  exact ⟨i,fun a ha hb => hh a (hw ha) (hw hb),
    (card_image_of_injective _ hin).trans card_attach,hw.trans hs⟩

end QXY.Polar
