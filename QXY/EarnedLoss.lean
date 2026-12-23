module

public import QXY.HarvestPlan
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Backward propagation of a lower bound on the retained fraction, including stopped and discarded branches. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Polar

open QXY.Mark

variable {I : Type} {S V A B T : Finset I} {i : I} {u p : ℝ} {f : Finset I → ℝ}
  {v w : ℕ → ℝ} {j N K H D : ℕ}


def futureSum (u : ℝ) (f : Finset I → ℝ) (w : ℕ → ℝ) (T B : Finset I) :=
  invert u (fun A => w (A ∪ T).card * Zp u f (A ∪ T)) B

theorem future_nn (hw : EndsAt K w) (hu : 0 ≤ u)
    (he : ∀ A ⊆ T ∪ B, A.card ≤ K → 0 ≤ Zp u f A) :
    0 ≤ futureSum u f w T B := by
  refine sum_nonneg fun A ha => mul_nonneg (pow_nonneg hu _) ?_
  by_cases h : (A ∪ T).card ≤ K
  · exact mul_nonneg (hw _).1 (he _ (union_subset
      ((mem_powerset.mp ha).trans subset_union_right) subset_union_left) h)
  simp [(hw _).2 (lt_of_not_ge h)]

theorem future_step (u : ℝ) (f : Finset I → ℝ) (w : ℕ → ℝ) (T : Finset I) (hi : i ∉ B) :
    futureSum u f w T (insert i B) =
      u * futureSum u f w T B + futureSum u f w (insert i T) B := by
  unfold futureSum
  rw [invert_insert _ _ hi]
  simp only [insert_union,union_insert]

structure Returns (w : ℕ → ℝ) where
  income : ℕ → ℕ → ℝ
  blank : ∀ j, income 0 j ≤ w j
  rate : ℕ → ℕ → ℝ
  step : ∀ b j, income (b+1) j ≠ 0 →
    income (b+1) j ≤ income b j ∧
    income (b+1) j ≤ rate b j*income b j+(1-rate b j)*income b (j+1)

theorem pair_income {a b d q X Y : ℝ} (hd : d ≤ a) (hq : d ≤ q*a+(1-q)*b)
    (h : 0 ≤ X+Y) (hy : 0 ≤ Y) (hl : q*(X+Y) ≤ X) :
    d*(X+Y) ≤ a*X+b*Y := by
  rcases le_total b a with h'|h'
  · linarith only [mul_le_mul_of_nonneg_right hq h,
      mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr h')]
  linarith only [mul_le_mul_of_nonneg_right hd h,mul_le_mul_of_nonneg_right h' hy]

namespace Returns

variable (R : Returns w)

structure Valid (R : Returns w) (K : ℕ) (u : ℝ) (f : Finset I → ℝ) (S : Finset I) : Prop where
  last : EndsAt K w
  pos : 0 ≤ u
  easy : ∀ A ⊆ S, A.card ≤ K → 0 ≤ Zp u f A
  cutoff : ∀ j > K, R.income 0 j = 0
  branch : ∀ T B : Finset I, ∀ i, i ∉ B → Disjoint T (insert i B) →
    T ∪ insert i B ⊆ S → R.income (B.card+1) T.card ≠ 0 →
      0 ≤ face u f T (insert i B) ∧ 0 ≤ face u f (insert i T) B ∧
        R.rate B.card T.card * face u f T (insert i B) ≤ u * face u f T B

theorem earn (h : R.Valid K u f S) (hd : Disjoint T B) (ht : T ∪ B ⊆ S) :
    R.income B.card T.card * face u f T B ≤ futureSum u f w T B := by
  induction B using Finset.induction_on generalizing T with
  | empty =>
    rw [union_empty] at ht
    rw [futureSum,invert_empty,empty_union,face_final,card_empty]
    by_cases hk : T.card ≤ K
    · exact mul_le_mul_of_nonneg_right (R.blank _) (h.easy _ ht hk)
    rw [h.cutoff _ (lt_of_not_ge hk),(h.last _).2 (lt_of_not_ge hk)]
  | @insert i B hi ih =>
    rw [card_insert_of_notMem hi]
    by_cases hv : R.income (B.card+1) T.card = 0
    · rw [hv,zero_mul]
      exact future_nn h.last h.pos fun _ ha => h.easy _ (ha.trans ht)
    obtain ⟨hn,hp,hq⟩ := h.branch T B i hi hd ht hv
    obtain ⟨he,hd⟩ := disjoint_insert_right.mp hd
    rw [union_insert] at ht
    have h₁ := ih hd ((subset_insert ..).trans ht)
    have h₂ := ih (disjoint_insert_left.mpr ⟨hi,hd⟩ : Disjoint (insert i T) B)
      (by rwa [insert_union])
    rw [card_insert_of_notMem he] at h₂
    obtain ⟨h₃,h₄⟩ := R.step _ _ hv
    rw [face_step _ _ _ he] at hn hq ⊢
    rw [future_step _ _ _ _ hi]
    exact (pair_income h₃ h₄ hn hp hq).trans (add_le_add
      (by rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left h₁ h.pos) h₂)

theorem lower (h : R.Valid K u f S) :
    R.income S.card 0 * f S ≤ harvest u f w S := by
  simpa only [card_empty,face_blank,futureSum,union_empty,harvest] using
    R.earn h (disjoint_empty_left S) (by simp)

end Returns

end QXY.Polar
