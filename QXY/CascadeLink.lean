module

public import QXY.LogTraverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A bound at one degree supplies all proper conditional faces at the next degree. -/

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


structure Link (F : Mark.Field I) (S : Finset I) (e : I → ℝ) (u C : ℝ)
    (m : ℕ) (W G r : ℝ) : Prop where
  cost : 0 ≤ G
  floor : 1 ≤ r
  cap : r ≤ 2
  given : ∀ T ⊆ S, T.card = m → ∃ w, Supply S T e G C w ∧
    (∀ j ∉ T, w j = 1) ∧ (∑ j ∈ S, w j) ≤ W
  read : ∀ T ⊆ S, T.card = m → ∀ w, Supply S T e G C w →
    ∀ φ, OnFace F S T φ → rel T u φ w r

theorem first_link (F : Mark.Field I) (S : Finset I) (e : I → ℝ) (u C : ℝ) :
    Link F S e u C 0 S.card 0 2 := by
  refine ⟨le_rfl,by norm_num,le_rfl,?_,?_⟩
  · intro T _ he
    rw [card_eq_zero.mp he]
    exact ⟨_,base_supply ..,by simp,by simp⟩
  intro T _ he
  rw [card_eq_zero.mp he]
  exact fun w _ φ _ => rel_empty ..

namespace Link
variable (h : Link F S e u C m W G r)
include h

theorem small (ht : T ⊆ S) (hm : T.card = m) :
    ∃ f, (∀ j, 1 ≤ f j) ∧ (∀ j ∉ T, f j = 1) ∧ (∑ j ∈ S, f j) ≤ W ∧
      ∀ φ, OnFace F S T φ → rel T u φ f r := by
  obtain ⟨f,hf,h₁,h₂⟩ := h.given T ht hm
  exact ⟨f,hf.one,h₁,h₂,h.read T ht hm f hf⟩

theorem shrink (ht : T ⊆ S) (ha : A ⊆ T) (hm : A.card = m)
    (hc : 0 ≤ C) (he : G ≤ P) (hw : Supply S T e P C w) :
    ∃ f, (∀ j, 1 ≤ f j) ∧ f ≤ w ∧ (∑ j ∈ S, f j) ≤ W ∧
      ∀ φ, OnFace F S A φ → rel A u φ f r := by
  obtain ⟨g,hg,_,h₂⟩ := h.given A (ha.trans ht) hm
  have h' := hw.combine ha hg h.cost hc he
  exact ⟨_,h'.one,fun _ => min_le_left ..,
    (sum_le_sum fun _ _ => min_le_right ..).trans h₂,h.read _ (ha.trans ht) hm _ h'⟩

theorem positive (ht : T ⊆ S) (hm : T.card = m)
    (hφ : OnFace F S T φ) : 0 < Zp u (bol φ) T := by
  obtain ⟨_,_,_,_,hh⟩ := h.small ht hm
  exact Reads.pos (hh _ hφ)

end Link

end QXY.Cascade
