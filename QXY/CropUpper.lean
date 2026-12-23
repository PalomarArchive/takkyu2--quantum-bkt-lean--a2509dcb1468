module

public import QXY.Crop
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A one-sided comparison for all orders below the total event budget. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Mark

open QXY.Ray

variable {I : Type} {S : Finset I} {a b y M : ℝ} {h f g : Finset I → ℝ}

variable {T B : Finset I} {u v z l r : ℝ} {i j : I}

variable {K H : ℕ} {W α β : ℝ}

structure Room (y W : ℝ) (K H : ℕ) : Prop where
  mag : 1 ≤ y
  fit : (y-1)*(K+1:ℝ) + H ≤ W

theorem Room.fits (h : Room y W K H) (ht : T.card ≤ K+1) (hs : T.card+S.card ≤ H) :
    T.card*y+S.card ≤ W := by
  have he : (T.card:ℝ) ≤ K+1 := by exact_mod_cast ht
  have hn : (T.card:ℝ)+S.card ≤ H := by exact_mod_cast hs
  linarith [h.fit,mul_le_mul_of_nonneg_left he (sub_nonneg.mpr h.mag)]

theorem Room.single (h : Room y W K H) (ht : T.card ≤ K) (hs : T.card+S.card+1 ≤ H) :
    (T.card+1:ℝ)*y+S.card ≤ W := by
  have he : (T.card:ℝ) ≤ K := by exact_mod_cast ht
  have hn : (T.card:ℝ)+S.card+1 ≤ H := by exact_mod_cast hs
  linarith [h.fit,mul_le_mul_of_nonneg_left he (sub_nonneg.mpr h.mag)]

variable (hf : FaceBound f u y W α β) (hu : 0 ≤ u) (hw : Room y W K H)
include hf hu hw

theorem compare_crop (hd : Disjoint T S) (ht : T.card ≤ K+1) (hs : T.card+S.card ≤ H) :
    0 ≤ crop u f K T S ∧ crop u f K T S ≤ face u f T S := by
  induction S using Finset.induction_on generalizing T with
  | empty =>
    by_cases hh : T.card ≤ K
    · rw [crop_blank _ _ hh,face_final]
      have hp := hf.pos hd (hw.fits ht hs)
      rw [face_final] at hp
      exact ⟨hp.le,le_rfl⟩
    rw [crop_full _ _ _ (lt_of_not_ge hh)]
    exact ⟨le_rfl,(hf.pos hd (hw.fits ht hs)).le⟩
  | @insert i S hi ih =>
    by_cases hh : T.card ≤ K
    · obtain ⟨hm,hg⟩ := disjoint_insert_right.mp hd
      rw [card_insert_of_notMem hi] at hs
      obtain ⟨h₁,h₂⟩ := ih hg ht (by omega)
      obtain ⟨h₃,h₄⟩ := ih (disjoint_insert_left.mpr ⟨hi,hg⟩ : Disjoint (insert i T) S)
        (by rw [card_insert_of_notMem hm]; omega) (by rw [card_insert_of_notMem hm]; omega)
      rw [crop_split _ _ _ _ hi,face_step _ _ _ hm]
      exact ⟨add_nonneg (mul_nonneg hu h₁) h₃,
        add_le_add (mul_le_mul_of_nonneg_left h₂ hu) h₄⟩
    rw [crop_full _ _ _ (lt_of_not_ge hh)]
    exact ⟨le_rfl,(hf.pos hd (hw.fits ht hs)).le⟩

theorem small_upper (hs : S.card ≤ H) : takeSmall u f K S ≤ f S := by
  have h := (compare_crop hf hu hw (disjoint_empty_left S) (by simp) (by simpa)).2
  rw [face_blank] at h
  exact h

end QXY.Mark
