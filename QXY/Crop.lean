module

public import QXY.FaceBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Sum over all completed branches up to a fixed number of marked clocks. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Mark

open QXY.Ray

variable {I : Type} {S : Finset I} {a b y M : ℝ} {h f g : Finset I → ℝ}

variable {T B : Finset I} {u v z l r : ℝ} {i j : I}

variable {K H : ℕ} {W α β : ℝ}

def crop (u : ℝ) (f : Finset I → ℝ) (K : ℕ) (T S : Finset I) :=
  invert u (fun A => if (A ∪ T).card ≤ K then Zp u f (A ∪ T) else 0) S

theorem crop_blank (u : ℝ) (f : Finset I → ℝ) (ht : T.card ≤ K) :
    crop u f K T ∅ = Zp u f T := by simp [crop,ht]

theorem crop_split (u : ℝ) (f : Finset I → ℝ) (K : ℕ) (T : Finset I) (hi : i ∉ S) :
    crop u f K T (insert i S) = u * crop u f K T S + crop u f K (insert i T) S := by
  unfold crop
  rw [invert_insert _ _ hi]
  simp only [insert_union,union_insert]

theorem crop_full (u : ℝ) (f : Finset I → ℝ) (S : Finset I) (he : K < T.card) :
    crop u f K T S = 0 := by
  refine sum_eq_zero fun A _ => ?_
  have hh := he.trans_le (card_le_card (subset_union_right (s₁ := A) (s₂ := T)))
  rw [select,ite_eq_right hh.not_ge,mul_zero]

def takeSmall (u : ℝ) (f : Finset I → ℝ) (K : ℕ) (S : Finset I) := crop u f K ∅ S

theorem takeSmall_eq (u : ℝ) (f : Finset I → ℝ) (K : ℕ) (S : Finset I) :
    takeSmall u f K S =
      ∑ A ∈ S.powerset, if A.card ≤ K then select u (Zp u f) S A else 0 := by
  simp [takeSmall,crop,invert,select,mul_ite]

theorem takeSmall_early (u : ℝ) (f : Finset I → ℝ) (h : S.card ≤ K) :
    takeSmall u f K S = f S := by
  rw [takeSmall_eq,← invert_twice u f S]
  exact sum_congr rfl fun A ha => ite_eq_left ((card_le_card (mem_powerset.mp ha)).trans h)

theorem takeSmall_nn (hu : 0 ≤ u) (f : Finset I → ℝ)
    (he : ∀ A, A.card ≤ K → 0 ≤ Zp u f A) (S : Finset I) : 0 ≤ takeSmall u f K S := by
  rw [takeSmall_eq]
  refine sum_nonneg fun A _ => ?_
  split
  · exact mul_nonneg (pow_nonneg hu _) (he _ ‹_›)
  exact le_rfl

end QXY.Mark
