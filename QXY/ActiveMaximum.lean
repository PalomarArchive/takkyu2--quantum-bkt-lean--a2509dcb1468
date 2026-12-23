module

public import QXY.ActiveBox
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A maximum with unused capacity solves all one-letter balance equations. -/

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


theorem maximum_eq (ht : T ⊆ S) (hg : 0 ≤ G) (hc : 0 ≤ C)
    (h : available S T e W G C w)
    (ha : ∀ f, available S T e W G C f → (∑ j ∈ S, f j) ≤ ∑ j ∈ S, w j)
    (hs : (∑ j ∈ S, w j) < W) (hi : i ∈ T) :
    w i-1 = ask S e G C w i := by
  obtain ⟨_,h₁,h₂,h₃⟩ := h
  by_contra hn
  have hh := (h₃ i hi).lt_of_ne hn
  let v := min (ask S e G C w i - (w i-1)) (W - ∑ j ∈ S, w j)
  have hp : 0 < v := lt_min (by linarith) (by linarith)
  let f := fun j => w j + if j = i then v else 0
  have hv : w ≤ f := by
    intro j
    unfold f
    split <;> linarith only [hp]
  have he : ∑ j ∈ S, f j = (∑ j ∈ S, w j) + v := by simp [f,sum_add_distrib,ht hi]
  have hf : available S T e W G C f := by
    refine ⟨?_,fun j => (h₁ j).trans (hv j),?_,?_⟩
    · rw [he]; linarith only [show v ≤ W-∑ j ∈ S, w j from min_le_right ..]
    · intro j hj
      have hm : j ≠ i := fun h' => hj (h' ▸ hi)
      rw [show f j = w j by simp [f,hm]]
      exact h₂ j hj
    intro j hj
    refine le_trans ?_ (ask_mono hg hc h₁ hv S e j)
    by_cases he : j = i
    · subst j
      simp only [f,ite_true]
      linarith only [show v ≤ ask S e G C w i-(w i-1) from min_le_left ..]
    simpa [f,he] using h₃ _ hj
  linarith only [ha f hf,he,hp]

structure Supply (S T : Finset I) (e : I → ℝ) (G C : ℝ) (w : I → ℝ) : Prop where
  one : ∀ j, 1 ≤ w j
  pays : ∀ i ∈ T, ask S e G C w i ≤ w i-1

theorem ask_smaller (hc : 0 ≤ C) (hg : 0 ≤ G) (he : G ≤ P) (hw : ∀ j, 1 ≤ w j)
    (hi : w i = f i) (hf : w ≤ f) (S : Finset I) (e : I → ℝ) :
    ask S e G C w i ≤ ask S e P C f i := by
  have hp := zero_le_one.trans (hw i)
  rw [ask,ask,← hi]
  exact mul_le_mul_of_nonneg_left (mul_le_mul he (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left (sum_le_sum fun j _ => hf j) hc)) (exp_pos _).le
    (hg.trans he)) hp

theorem Supply.combine (h : Supply S T e P C w) (ht : A ⊆ T) (h' : Supply S A e G C f)
    (hg : 0 ≤ G) (hc : 0 ≤ C) (he : G ≤ P) :
    Supply S A e G C (fun j => min (w j) (f j)) := by
  have hz (j) := le_min (h.one j) (h'.one j)
  refine ⟨hz,fun i hi => ?_⟩
  rcases le_total (w i) (f i) with hv|hv
  · refine (ask_smaller hc hg he hz (min_eq_left hv) (fun _ => min_le_left ..) _ _).trans ?_
    rw [min_eq_left hv]; exact h.pays i (ht hi)
  refine (ask_smaller hc hg le_rfl hz (min_eq_right hv) (fun _ => min_le_right ..) _ _).trans ?_
  rw [min_eq_right hv]; exact h'.pays _ hi

end QXY.Cascade
