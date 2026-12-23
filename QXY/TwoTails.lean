module

public import QXY.Settings
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Two families of rare events. No independence between the families is needed. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Ray

variable {X Y : Type} {w : Y → ℝ} {P Q : X → Y → Prop}

def AllIn (P : X → Y → Prop) (S : Finset X) (y : Y) := ∀ x ∈ S, P x y

def Light (w : Y → ℝ) (P : X → Y → Prop) :=
  ∀ S : Finset X, (∑' y, w y * bit (AllIn P S y)) ≤ tiny^S.card * (∑' y, w y)

def shock (P Q : X → Y → Prop) (S : Finset X) (y : Y) :=
  ∏ x ∈ S, (if ¬P x y ∧ ¬Q x y then tiny else 1)

def tested (w : Y → ℝ) (P Q : X → Y → Prop) (S A B : Finset X) (y : Y) :=
  w y * bit (AllIn P A y ∧ AllIn Q B y) * shock P Q S y

theorem shock_nn (P Q : X → Y → Prop) (S : Finset X) (y : Y) :
    0 ≤ shock P Q S y := by
  apply prod_nonneg
  intro x _
  split
  · exact tiny_pos.le
  exact zero_le_one

theorem shock_le (P Q : X → Y → Prop) (S : Finset X) (y : Y) :
    shock P Q S y ≤ 1 := by
  refine prod_le_one₀ ?_ ?_
  · intro x _
    split
    · exact tiny_pos.le
    exact zero_le_one
  intro x _
  split
  · exact tiny_le
  exact le_rfl

theorem tested_weight (hw : Weight w) (P Q : X → Y → Prop) (S A B : Finset X) :
    Weight (tested w P Q S A B) :=
  (hw.mask (fun y => AllIn P A y ∧ AllIn Q B y)).test (shock_nn P Q S) (shock_le P Q S)

def unitCost := rare/4

theorem unit_pos : 0 < unitCost := div_pos rare_pos (by norm_num)
theorem unitCost_le : unitCost ≤ 1 := by unfold unitCost; linarith [rare_small]

theorem both_light (hw : Weight w) (hp : Light w P) (hq : Light w Q)
    (A B : Finset X) :
    (∑' y, tested w P Q ∅ A B y) ≤ unitCost^(A.card + B.card) * (∑' y, w y) := by
  have hs := (tested_weight hw P Q ∅ A B).sum
  have hm : 0 ≤ ∑' y, w y := tsum_nonneg hw.nn
  have ht : tiny = unitCost^2 := rfl
  rcases le_total A.card B.card with h|h
  · refine le_trans ?_ (le_trans (hq B) (mul_le_mul_of_nonneg_right ?_ hm))
    · refine hs.tsum_le_tsum (fun y => ?_) (hw.mask (AllIn Q B)).sum
      simp only [tested,shock,prod_empty,mul_one]
      exact mul_le_mul_of_nonneg_left (bit_mono And.right) (hw.nn y)
    rw [ht,← pow_mul]
    exact pow_le_pow_of_le_one unit_pos.le unitCost_le (by omega)
  refine le_trans ?_ (le_trans (hp A) (mul_le_mul_of_nonneg_right ?_ hm))
  · refine hs.tsum_le_tsum (fun y => ?_) (hw.mask (AllIn P A)).sum
    simp only [tested,shock,prod_empty,mul_one]
    exact mul_le_mul_of_nonneg_left (bit_mono And.left) (hw.nn y)
  rw [ht,← pow_mul]
  exact pow_le_pow_of_le_one unit_pos.le unitCost_le (by omega)

variable [DecidableEq X]

theorem test_step (hw : Weight w) (P Q : X → Y → Prop) (S A B : Finset X) {x : X} (hx : x ∉ S)
    (y : Y) :
    tested w P Q (insert x S) A B y ≤ tiny * tested w P Q S A B y +
      tested w P Q S (insert x A) B y + tested w P Q S A (insert x B) y := by
  have he (T : X → Y → Prop) (U : Finset X) :
      AllIn T (insert x U) y ↔ T x y ∧ AllIn T U y := by simp [AllIn]
  have hh : (if ¬P x y ∧ ¬Q x y then tiny else 1) ≤ tiny + bit (P x y) + bit (Q x y) := by
    by_cases hp : P x y <;> by_cases hq : Q x y <;> simp [bit,hp,hq] <;> linarith [tiny_pos]
  have hn := (tested_weight hw P Q S A B).nn y
  have hd := mul_le_mul_of_nonneg_right hh hn
  simp only [tested,shock,prod_insert hx,he,bit_and] at hd ⊢
  linarith only [hd]

theorem light_combo (hw : Weight w) (hp : Light w P) (hq : Light w Q)
    (S A B : Finset X) (ha : Disjoint S A) (hb : Disjoint S B) :
    (∑' y, tested w P Q S A B y) ≤ rare^S.card * unitCost^(A.card+B.card) * (∑' y, w y) := by
  induction S using Finset.induction_on generalizing A B with
  | empty => simpa using both_light hw hp hq A B
  | @insert x S hx ih =>
    obtain ⟨h₁,ha⟩ := disjoint_insert_left.mp ha
    obtain ⟨h₂,hb⟩ := disjoint_insert_left.mp hb
    have H := ih A B ha hb
    have H₁ := ih (insert x A) B (disjoint_insert_right.mpr ⟨hx,ha⟩) hb
    have H₂ := ih A (insert x B) ha (disjoint_insert_right.mpr ⟨hx,hb⟩)
    have hh := fun U V W => (tested_weight hw P Q U V W).sum
    have H₃ := ((hh S A B).mul_left tiny).add (hh S (insert x A) B)
    refine ((hh (insert x S) A B).tsum_le_tsum (test_step hw P Q S A B hx)
      (H₃.add (hh S A (insert x B)))).trans ?_
    rw [H₃.tsum_add (hh S A (insert x B)),
      ((hh S A B).mul_left tiny).tsum_add (hh S (insert x A) B),tsum_mul_left]
    refine (add_le_add (add_le_add (mul_le_mul_of_nonneg_left H tiny_pos.le) H₁) H₂).trans ?_
    rw [card_insert_of_notMem hx,card_insert_of_notMem h₁,card_insert_of_notMem h₂,
      Nat.add_right_comm A.card 1 B.card,← Nat.add_assoc A.card B.card 1,pow_succ,pow_succ]
    have he : tiny + unitCost + unitCost ≤ rare := by
      have h : tiny = unitCost^2 := rfl
      have hh : unitCost = rare/4 := rfl
      nlinarith [unit_pos,unitCost_le]
    have h₃ := rare_pos
    have h₄ := unit_pos
    have h₅ : 0 ≤ ∑' y, w y := tsum_nonneg hw.nn
    linarith only [mul_le_mul_of_nonneg_right he
      (show 0 ≤ rare^S.card * unitCost^(A.card+B.card) * (∑' y, w y) by positivity)]

theorem light_bound (hw : Weight w) (hp : Light w P) (hq : Light w Q) (S : Finset X) :
    (∑' y, w y * shock P Q S y) ≤ rare^S.card * (∑' y, w y) := by
  simpa [tested,AllIn,bit] using light_combo hw hp hq S ∅ ∅ (by simp) (by simp)

end QXY.Ray
