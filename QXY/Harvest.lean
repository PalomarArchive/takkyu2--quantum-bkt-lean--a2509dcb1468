module

public import QXY.RollPlan
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The averaged order construction gives coefficients that work without a choice of clock ordering. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Polar

open QXY.Mark

variable {I : Type} {S V A B T : Finset I} {i : I} {u p : ℝ} {f : Finset I → ℝ}
  {v w : ℕ → ℝ} {j N K H D : ℕ}


def harvest (u : ℝ) (f : Finset I → ℝ) (w : ℕ → ℝ) (S : Finset I) :=
  invert u (fun A => w A.card * Zp u f A) S

theorem harvest_eq (u : ℝ) (f : Finset I → ℝ) (w : ℕ → ℝ) (S : Finset I) :
    harvest u f w S = ∑ A ∈ S.powerset, w A.card * select u (Zp u f) S A := by
  refine sum_congr rfl fun A _ => ?_
  simp only [select]
  ring

theorem harvest_mono (hu : 0 ≤ u)
    (h : ∀ A ⊆ S, v A.card ≠ w A.card → v A.card ≤ w A.card ∧ 0 ≤ Zp u f A) :
    harvest u f v S ≤ harvest u f w S := by
  rw [harvest_eq,harvest_eq]
  refine sum_le_sum fun A ha => ?_
  by_cases he : v A.card = w A.card
  · rw [he]
  obtain ⟨hle,hp⟩ := h _ (mem_powerset.mp ha) he
  exact mul_le_mul_of_nonneg_right hle (mul_nonneg (pow_nonneg hu _) hp)

namespace RollPlan

variable (P : RollPlan N)

theorem run (h : P.Suitable u f S) (hs : V ∪ B ⊆ S) (hd : Disjoint V B)
    (hn : B.card+V.card ≤ N) (hu : 0 ≤ u) (hf : ∀ A, 0 ≤ f A) :
    pull u f (P.credit B.card) V B ≤ f (V ∪ B) := by
  induction V using Finset.strongInductionOn generalizing B with
  | _ V ih =>
    rcases V.eq_empty_or_nonempty with rfl|hne
    · simp only [pull,invert_empty,face_blank,empty_union,card_empty]
      exact mul_le_of_le_one_left (hf B) (P.beginCost _ (by simpa using hn))
    have hv := card_pos.mpr hne
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < V.card by exact_mod_cast hv)
    refine (P.advance h hs hd hv hn hu).trans ?_
    conv_rhs => rw [← nsmul_eq_mul,← sum_const]
    refine sum_le_sum fun i hi => (P.reduce h hs hd hi hn hu).trans ?_
    have hm := disjoint_left.mp hd hi
    have hs' : V.erase i ∪ insert i B = V ∪ B := by
      rw [union_insert,← insert_union,insert_erase hi]
    rw [← hs']
    exact ih _ (erase_ssubset hi) (by rwa [hs']) (disjoint_insert_right.mpr
      ⟨notMem_erase _ _,hd.mono_left (erase_subset ..)⟩)
      (by rw [card_insert_of_notMem hm]; have := card_erase_add_one hi; omega)

theorem harvest_le (h : P.Suitable u f S) (hs : S.card ≤ N) (hu : 0 ≤ u) (hf : ∀ A, 0 ≤ f A) :
    harvest u f (P.credit 0) S ≤ f S := by
  have he := P.run h (show S ∪ ∅ ⊆ S by simp)
    (disjoint_empty_right S) (by simpa) hu hf
  simpa only [harvest,pull,card_empty,union_empty,face_final] using he

end RollPlan

end QXY.Polar
