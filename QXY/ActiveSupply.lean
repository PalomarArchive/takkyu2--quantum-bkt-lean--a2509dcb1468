module

public import QXY.ActiveCharge
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A scalar inequality gives a simultaneous bound on every active weight. -/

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


def Fits (N j : ℕ) (W G C : ℝ) :=
  (N:ℝ) ≤ W ∧ 0 ≤ G ∧ 0 ≤ C ∧ C*W < 2 ∧
    G*exp (C/2*W)*(W-((N:ℝ)-j)+extra C (W-((N:ℝ)-j)) ((N:ℝ)-j)) < W-N

theorem supply (hs : Signs e S) (ht : T ⊆ S)
    (hh : Fits S.card T.card W G C) :
    ∃ w, Supply S T e G C w ∧ (∀ j ∉ T, w j = 1) ∧ ∑ j ∈ S, w j ≤ W := by
  obtain ⟨hw,hg,hc,hb,h⟩ := hh
  obtain ⟨w,hm,ha⟩ := available_max ht e hw hg C
  have hl : (∑ j ∈ S, w j) < W := hm.1.lt_of_ne fun he =>
    h.not_ge (total_cost ht hs hm he hg hc hb)
  exact ⟨w,⟨hm.2.1,fun _ hi => (maximum_eq ht hg hc hm ha hl hi).ge⟩,hm.2.2.1,hl.le⟩

theorem base_supply (S : Finset I) (e : I → ℝ) (G C : ℝ) :
    Supply S ∅ e G C (fun _ => 1) := ⟨fun _ => le_rfl,by simp⟩

theorem Supply.step (h : Supply S T e P C w) (hs : Signs e S) (ht : A ⊆ T) (hv : T ⊆ S)
    (he : G ≤ P) (hh : Fits S.card A.card W G C) :
    ∃ f, Supply S A e G C f ∧ (∀ j ∉ A, f j = 1) ∧ (∑ j ∈ S, f j) ≤ W ∧ f ≤ w := by
  obtain ⟨g,hg,h₁,h₂⟩ := supply hs (ht.trans hv) hh
  refine ⟨_,h.combine ht hg hh.2.1 hh.2.2.1 he,fun j hj => ?_,
    (sum_le_sum fun _ _ => min_le_right ..).trans h₂,fun _ => min_le_left ..⟩
  rw [h₁ j hj]
  exact min_eq_right (h.one j)

end QXY.Cascade
