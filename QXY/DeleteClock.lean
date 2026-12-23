module

public import QXY.Crop
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Averaging the deletion of a clock counts every accepted term with its unmarked multiplicity. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Mark

open QXY.Ray

variable {I : Type} {S : Finset I} {a b y M : ℝ} {h f g : Finset I → ℝ}

variable {T B : Finset I} {u v z l r : ℝ} {i j : I}

variable {K H : ℕ} {W α β : ℝ}

def bill (u : ℝ) (f : Finset I → ℝ) (K : ℕ) (S A : Finset I) :=
  if A.card ≤ K then select u (Zp u f) S A else 0

theorem marked_delete (u : ℝ) (f : Finset I → ℝ) (K : ℕ) (hi : i ∈ S) :
    u * takeSmall u f K (S.erase i) =
      ∑ A ∈ S.powerset, bit (i ∉ A) * bill u f K S A := by
  have h : (S.erase i).powerset = S.powerset.filter (fun A => i ∉ A) := by
    ext
    rw [mem_filter,mem_powerset,mem_powerset,subset_erase]
  rw [takeSmall_eq,h,sum_filter,mul_sum]
  refine sum_congr rfl fun A ha => ?_
  by_cases he : i ∈ A
  · rw [ite_eq_right (not_not.mpr he),bit_false (not_not.mpr he),zero_mul,mul_zero]
  rw [ite_eq_left he,bit_true he,one_mul,bill]
  have hh := select_skip u (Zp u f) (notMem_erase i S)
    (subset_erase.mpr ⟨mem_powerset.mp ha,he⟩)
  rw [insert_erase hi] at hh
  split <;> simp [hh]

theorem bill_nn (hu : 0 ≤ u) (hf : ∀ A, A.card ≤ K → 0 ≤ Zp u f A) (S A : Finset I) :
    0 ≤ bill u f K S A := by
  unfold bill
  split
  · exact mul_nonneg (pow_nonneg hu _) (hf _ ‹_›)
  exact le_rfl

theorem delete_sum (hu : 0 ≤ u) (hf : ∀ A, A.card ≤ K → 0 ≤ Zp u f A) (S : Finset I) :
    (S.card-(K:ℝ))*takeSmall u f K S ≤ u * ∑ i ∈ S, takeSmall u f K (S.erase i) := by
  have he : (∑ i ∈ S, u * takeSmall u f K (S.erase i)) =
      ∑ i ∈ S, ∑ A ∈ S.powerset, bit (i ∉ A) * bill u f K S A :=
    sum_congr rfl fun _ hi => marked_delete _ _ _ hi
  rw [mul_sum _ _ u,he,sum_comm,takeSmall_eq,mul_sum]
  refine sum_le_sum fun A ha => ?_
  change _ * bill u f K S A ≤ _
  rw [← sum_mul]
  by_cases hh : A.card ≤ K
  · refine mul_le_mul_of_nonneg_right ?_ (bill_nn hu hf ..)
    have ht : (∑ i ∈ S, bit (i ∉ A)) = ((S \ A).card:ℝ) := by
      rw [show S \ A = S.filter (fun i => i ∉ A) by ext; simp, ← sum_boole]
      apply sum_congr rfl
      intro i _
      by_cases hi : i ∈ A <;> simp [bit,hi]
    rw [ht,card_sdiff_of_subset (mem_powerset.mp ha),
      Nat.cast_sub (card_le_card (mem_powerset.mp ha))]
    have hh' : (A.card:ℝ) ≤ K := by exact_mod_cast hh
    linarith
  simp [bill,hh]

end QXY.Mark
