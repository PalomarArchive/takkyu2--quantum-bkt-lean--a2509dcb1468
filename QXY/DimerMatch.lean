module

public import QXY.Checkerboard
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Pair every extra defect to a distinct independent defect, using both colors of the torus. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Polar

variable {n : ℕ} {S B : Finset (Site n)}

theorem checker_sparse (he : Even (side n)) (U : Finset ↥(B \ S)) (a : ZMod 2) :
    Sparse ((U.filter fun x : ↥(B \ S) => shade he x.val = a).image Subtype.val) := by
  intro e h₁ h₂
  have hh : NextTo (src e) (dst e) := ⟨e,rfl,rfl⟩
  have hx {x : Site n} (h : x ∈ (U.filter fun x : ↥(B \ S) => shade he x.val = a).image Subtype.val) :
      shade he x = a := by
    obtain ⟨v,hv,rfl⟩ := mem_image.mp h
    exact (mem_filter.mp hv).2
  have h := hh.flip he
  rw [hx h₁,hx h₂] at h
  exact one_ne_zero (add_left_cancel (h.symm.trans (add_zero a).symm))

theorem Maximum.matching (h : Maximum B S) (he : Even (side n)) :
    ∃ f : ↥(B \ S) → Site n, Function.Injective f ∧ ∀ x, f x ∈ mates S x.val := by
  apply (all_card_le_biUnion_card_iff_existsInjective' fun x : ↥(B \ S) => mates S x.val).mp
  intro U
  let U' (a : ZMod 2) := U.filter fun x : ↥(B \ S) => shade he x.val = a
  let W (a : ZMod 2) := (U' a).biUnion fun x : ↥(B \ S) => mates S x.val
  have hal (a : ZMod 2) : (U' a).card ≤ (W a).card := h.hall_single (checker_sparse he U a)
  have hz : U = U' 0 ∪ U' 1 := by
    ext x
    have hd : (shade he x.val) = 0 ∨ (shade he x.val) = 1 := (show ∀ z : ZMod 2, z = 0 ∨ z = 1 by decide) _
    simp only [U', mem_union, mem_filter,← and_or_left,hd,and_true]
  have hn {a : ZMod 2} {x : Site n} (hx : x ∈ W a) : shade he x = a+1 := by
    obtain ⟨y,hy,hv⟩ := mem_biUnion.mp hx
    rw [((mem_filter.mp hv).2).flip he,(mem_filter.mp hy).2]
  have hd : Disjoint (U' 0) (U' 1) := disjoint_left.mpr fun _ h₁ h₂ =>
    zero_ne_one (((mem_filter.mp h₁).2).symm.trans (mem_filter.mp h₂).2)
  have hw : Disjoint (W 0) (W 1) := disjoint_left.mpr fun _ h₁ h₂ =>
    zero_ne_one (add_right_cancel ((hn h₁).symm.trans (hn h₂)))
  rw [hz,union_biUnion,card_union_of_disjoint hd,card_union_of_disjoint hw]
  exact Nat.add_le_add (hal 0) (hal 1)

end QXY.Polar
