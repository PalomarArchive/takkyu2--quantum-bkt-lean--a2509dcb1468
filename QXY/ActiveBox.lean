module

public import QXY.VariationalCost
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Compactness of the set of feasible active weights with fixed total budget. -/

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


def ask (S : Finset I) (e : I → ℝ) (G C : ℝ) (w : I → ℝ) (i : I) :=
  w i * (G * exp (C * ∑ j ∈ opposite S e i, w j))

def available (S T : Finset I) (e : I → ℝ) (W G C : ℝ) (w : I → ℝ) :=
  (∑ j ∈ S, w j) ≤ W ∧ (∀ j, 1 ≤ w j) ∧ (∀ j ∉ T, w j = 1) ∧
  ∀ j ∈ T, w j-1 ≤ ask S e G C w j

theorem ask_mono (hg : 0 ≤ G) (hc : 0 ≤ C) (hw : ∀ j, 1 ≤ w j)
    (hle : w ≤ f) (S : Finset I) (e : I → ℝ) (i : I) :
    ask S e G C w i ≤ ask S e G C f i := by
  unfold ask
  have hp := zero_le_one.trans (hw i)
  exact mul_le_mul (hle i) (mul_le_mul_of_nonneg_left
    (exp_le_exp.mpr (mul_le_mul_of_nonneg_left (sum_le_sum fun j _ => hle j) hc)) hg)
    (mul_nonneg hg (exp_pos _).le) (hp.trans (hle i))

theorem coord_sum (S : Finset I) : Continuous (fun f : I → ℝ => ∑ j ∈ S, f j) :=
  continuous_finsetSum S (fun j _ => continuous_apply j)

theorem ask_continuous (S : Finset I) (e : I → ℝ) (G C : ℝ) (i : I) :
    Continuous (fun w => ask S e G C w i) :=
  (continuous_apply i).mul (continuous_const.mul
    (Real.continuous_exp.comp (continuous_const.mul (coord_sum (opposite S e i)))))

theorem available_compact (ht : T ⊆ S) (e : I → ℝ) (W G C : ℝ) :
    IsCompact {w : I → ℝ | available S T e W G C w} := by
  refine (isCompact_Icc (a:=fun _ : I => (1:ℝ)) (b:=fun _ => W+1)).of_isClosed_subset ?_ ?_
  · unfold available
    simp only [Set.ofPred_and,Set.ofPred_forall]
    refine (isClosed_le (coord_sum S) continuous_const).inter
      ((isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter
        ((isClosed_iInter fun i => isClosed_iInter fun _ =>
          isClosed_eq (continuous_apply i) continuous_const).inter ?_))
    exact isClosed_iInter fun i => isClosed_iInter fun _ =>
      isClosed_le ((continuous_apply i).sub continuous_const) (ask_continuous S e G C i)
  rintro w ⟨h,h₁,h₂,_⟩
  refine ⟨h₁,fun i => ?_⟩
  have hn (j : I) (_ : j ∈ S) := zero_le_one.trans (h₁ j)
  change w i ≤ W+1
  by_cases hi : i ∈ T
  · linarith only [h,single_le_sum hn (ht hi)]
  rw [h₂ _ hi]
  linarith only [h,sum_nonneg hn]

theorem available_max (ht : T ⊆ S) (e : I → ℝ) (hW : (S.card:ℝ) ≤ W)
    (hg : 0 ≤ G) (C : ℝ) : ∃ w : I → ℝ, available S T e W G C w ∧
      ∀ f, available S T e W G C f → (∑ j ∈ S, f j) ≤ ∑ j ∈ S, w j := by
  have h : available S T e W G C (fun _ => 1) := by
    refine ⟨by simpa,fun _ => le_rfl,fun _ _ => rfl,fun _ _ => ?_⟩
    rw [sub_self,ask]; positivity
  obtain ⟨w,hw,ha⟩ := (available_compact ht e W G C).exists_isMaxOn ⟨_,h⟩ (coord_sum S).continuousOn
  exact ⟨w,hw,fun _ hf => ha hf⟩

end QXY.Cascade
