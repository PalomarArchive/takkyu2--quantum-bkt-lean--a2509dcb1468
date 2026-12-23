module

public import QXY.CropUpper
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! An exponential moment bound on branches that hit the mark limit. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Mark

open QXY.Ray

variable {I : Type} {S : Finset I} {a b y M : ℝ} {h f g : Finset I → ℝ}

variable {T B : Finset I} {u v z l r : ℝ} {i j : I}

variable {K H : ℕ} {W α β : ℝ}

structure Penalty (u β v z : ℝ) : Prop where
  low : 1 ≤ z
  high : z ≤ v
  cost : u+β*v ≤ z*(u+β)

theorem Penalty.step (h : Penalty u β v z) {X Y : ℝ} (hx : 0 ≤ X) (hy : Y ≤ β*X) :
    u*X + Y*v ≤ (u*X+Y)*z := by
  linarith only [mul_le_mul_of_nonneg_right h.cost hx,
    mul_le_mul_of_nonneg_right hy (sub_nonneg.mpr h.high)]

variable (hf : FaceBound f u y W α β) (hu : 0 ≤ u) (hw : Room y W K H) (he : Penalty u β v z)
include hf hu hw he

theorem crop_loss (hd : Disjoint T S) (ht : T.card ≤ K+1) (hs : T.card+S.card ≤ H) :
    (face u f T S - crop u f K T S)*v^(K+1) ≤
      face u f T S*z^S.card*v^T.card := by
  have hz : 0 ≤ z := zero_le_one.trans he.low
  have hv : 0 ≤ v := hz.trans he.high
  induction S using Finset.induction_on generalizing T with
  | empty =>
    have hp := (hf.pos hd (hw.fits ht hs)).le
    by_cases hh : T.card ≤ K
    · rw [crop_blank _ _ hh,← face_final,sub_self,zero_mul]
      positivity
    rw [crop_full _ _ _ (lt_of_not_ge hh),sub_zero,card_empty,pow_zero,mul_one,
      show T.card = K+1 by omega]
  | @insert i S hi ih =>
    have hp := (hf.pos hd (hw.fits ht hs)).le
    by_cases hh : T.card ≤ K
    · obtain ⟨hm,hg⟩ := disjoint_insert_right.mp hd
      rw [card_insert_of_notMem hi] at hs
      have ha := ih hg ht (by omega)
      have hd' := (disjoint_insert_left.mpr ⟨hi,hg⟩ : Disjoint (insert i T) S)
      have hb := ih hd' (by rw [card_insert_of_notMem hm]; omega)
        (by rw [card_insert_of_notMem hm]; omega)
      have hr := hf.ratio hd' hm (hw.single hh (by omega))
      have ht' := he.step (hf.pos hg (hw.fits ht (by omega))).le hr.2
      rw [card_insert_of_notMem hm,pow_succ v T.card] at hb
      rw [crop_split _ _ _ _ hi,face_step _ _ _ hm,card_insert_of_notMem hi,pow_succ z S.card]
      linarith only [mul_le_mul_of_nonneg_left ha hu,hb,
        mul_le_mul_of_nonneg_right ht' (show 0 ≤ z^S.card*v^T.card by positivity)]
    rw [crop_full _ _ _ (lt_of_not_ge hh),sub_zero,show T.card = K+1 by omega]
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hp (one_le_pow₀ he.low))
      (pow_nonneg hv _)

theorem small_lower (hs : S.card ≤ H) :
    (f S - takeSmall u f K S)*v^(K+1) ≤ f S*z^S.card := by
  have h := crop_loss hf hu hw he (disjoint_empty_left S) (by simp) (by simpa)
  rwa [face_blank,card_empty,pow_zero,mul_one] at h

end QXY.Mark
