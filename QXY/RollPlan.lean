module

public import QXY.RollFace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A stopping rule indexed by the number of waiting clocks and the number already marked. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Polar

open QXY.Mark

variable {I : Type} {S V A B T : Finset I} {i : I} {u p : ℝ} {f : Finset I → ℝ}
  {v w : ℕ → ℝ} {j N K H D : ℕ}


theorem roll_shorter {k l j : ℕ} (hk : 0 < k) (hl : k ≤ l)
    (h : (l:ℝ)*p ≤ rollStep w l j) (ha : w j ≤ w (j-1)) :
    (k:ℝ)*p ≤ rollStep w k j := by
  have hi : (k:ℝ) ≤ l := by exact_mod_cast hl
  have hx : (0:ℝ) < k := by exact_mod_cast hk
  unfold rollStep at *
  apply le_of_mul_le_mul_left _ (hx.trans_le hi)
  linarith only [mul_le_mul_of_nonneg_left h hx.le,
    mul_nonneg (mul_nonneg (sub_nonneg.mpr hi) (Nat.cast_nonneg (α:=ℝ) j)) (sub_nonneg.mpr ha)]

structure RollPlan (N : ℕ) where
  valid : ℕ → ℕ → Prop
  credit : ℕ → ℕ → ℝ
  play : ℕ → ℕ → ℝ
  beginCost : ∀ b ≤ N, credit b 0 ≤ 1
  stage : ∀ b < N, ∀ j, b+j < N → play b j ≤ credit (b+1) j
  paid : ∀ b < N, ∀ j, b+j < N → play b j ≠ credit (b+1) j → valid (b+1) j
  future : ∀ b < N, ∀ j, b+j ≤ N →
    ((N-b:ℕ):ℝ)*credit b j ≤ rollStep (play b) (N-b) j
  fall : ∀ b < N, ∀ j, b+j ≤ N → play b j ≤ play b (j-1)
  stop : ∀ b < N, ∀ j, b+j ≤ N → ¬ valid b j →
    credit b j = 0 ∧ play b j = 0 ∧ (j = 0 ∨ play b (j-1) = 0)

namespace RollPlan

variable (P : RollPlan N)

def Suitable (P : RollPlan N) (u : ℝ) (f : Finset I → ℝ) (S : Finset I) :=
  ∀ A B : Finset I, A ∪ B ⊆ S → Disjoint A B → P.valid B.card A.card → 0 ≤ face u f A B

theorem advance (h : P.Suitable u f S) (hs : V ∪ B ⊆ S) (hd : Disjoint V B)
    (hk : 0 < V.card) (hn : B.card+V.card ≤ N) (hu : 0 ≤ u) :
    V.card * pull u f (P.credit B.card) V B ≤
      ∑ i ∈ V, pull u f (P.play B.card) (V.erase i) (insert i B) := by
  have hb : B.card < N := by omega
  rw [pull_sum,scale_pull]
  refine pull_mono hu fun A ha he => ?_
  have hi := card_le_card ha
  have hy : B.card+A.card ≤ N := by omega
  have hv : P.valid B.card A.card := by
    by_contra hz
    obtain ⟨h₁,h₂,h₃⟩ := P.stop _ hb _ hy hz
    apply he
    rw [h₁,rollStep,h₂]
    rcases h₃ with h₃|h₃ <;> simp [h₃]
  exact ⟨h A B ((union_subset_union ha (Subset.refl B)).trans hs) (hd.mono_left ha) hv,
    roll_shorter hk (show V.card ≤ N-B.card by omega)
      (P.future _ hb _ hy) (P.fall _ hb _ hy)⟩

theorem reduce (h : P.Suitable u f S) (hs : V ∪ B ⊆ S) (hd : Disjoint V B)
    (hi : i ∈ V) (hn : B.card+V.card ≤ N) (hu : 0 ≤ u) :
    pull u f (P.play B.card) (V.erase i) (insert i B) ≤
      pull u f (P.credit (insert i B).card) (V.erase i) (insert i B) := by
  have hm := disjoint_left.mp hd hi
  rw [card_insert_of_notMem hm]
  refine pull_mono hu fun A ha he => ?_
  have hy : B.card+A.card < N := by
    have h₁ := card_le_card ha
    have h₂ := card_erase_add_one hi
    omega
  have hb : B.card < N := by omega
  have hs' : V.erase i ∪ insert i B = V ∪ B := by
    rw [union_insert,← insert_union,insert_erase hi]
  refine ⟨h _ _ ((union_subset_union ha (Subset.refl _)).trans (hs'.symm ▸ hs)) ?_ ?_,
    P.stage _ hb _ hy⟩
  · exact disjoint_insert_right.mpr ⟨(subset_erase.mp ha).2,hd.mono_left (subset_erase.mp ha).1⟩
  rw [card_insert_of_notMem hm]
  exact P.paid _ hb _ hy he

end RollPlan

end QXY.Polar
