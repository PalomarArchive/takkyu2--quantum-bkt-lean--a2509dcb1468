module

public import QXY.Harvest
public import QXY.DeletionBand
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Continuation by deleting a uniformly chosen clock. The allowance is degree dependent. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Polar

open QXY.Mark

variable {I : Type} {S V A B T : Finset I} {i : I} {u p : ℝ} {f : Finset I → ℝ}
  {v w : ℕ → ℝ} {j N K H D : ℕ}


theorem paid_drop (u : ℝ) (f : Finset I → ℝ) (w : ℕ → ℝ) (hi : i ∈ S) :
    u * harvest u f w (S.erase i) =
      ∑ A ∈ S.powerset, QXY.Ray.bit (i ∉ A) * (w A.card * select u (Zp u f) S A) := by
  have h : (S.erase i).powerset = S.powerset.filter (fun A => i ∉ A) := by
    ext
    rw [mem_filter,mem_powerset,mem_powerset,subset_erase]
  rw [harvest_eq,h,sum_filter,mul_sum]
  refine sum_congr rfl fun A ha => ?_
  by_cases he : i ∈ A
  · rw [ite_eq_right (not_not.mpr he),QXY.Ray.bit_false (not_not.mpr he),zero_mul,mul_zero]
  rw [ite_eq_left he,QXY.Ray.bit_true he,one_mul]
  have hh := select_skip u (Zp u f) (notMem_erase i S)
    (subset_erase.mpr ⟨mem_powerset.mp ha,he⟩)
  rw [insert_erase hi] at hh
  rw [hh]
  ring

theorem harvest_drop (u : ℝ) (f : Finset I → ℝ) (w : ℕ → ℝ) (S : Finset I) :
    u * ∑ i ∈ S, harvest u f w (S.erase i) =
      harvest u f (fun j => (S.card-(j:ℝ))*w j) S := by
  rw [mul_sum,sum_congr rfl (fun i hi => paid_drop u f w hi),
    sum_comm,harvest_eq]
  refine sum_congr rfl fun A ha => ?_
  have ht : (∑ i ∈ S, QXY.Ray.bit (i ∉ A)) = (S.card-(A.card:ℝ)) := by
    have hs := mem_powerset.mp ha
    rw [← Nat.cast_sub (card_le_card hs),← card_sdiff_of_subset hs,
      show S \ A = S.filter (fun i => i ∉ A) by ext; simp,← sum_boole]
    apply sum_congr rfl
    intro i _
    by_cases hi : i ∈ A <;> simp [QXY.Ray.bit,hi]
  rw [← sum_mul,ht,mul_assoc]

def EndsAt (K : ℕ) (w : ℕ → ℝ) := ∀ j, 0 ≤ w j ∧ (K < j → w j = 0)

theorem shift_harvest (hu : 0 ≤ u) (hv : EndsAt K v) (hw : EndsAt K w)
    (hf : ∀ A ⊆ S, A.card ≤ K → 0 ≤ Zp u f A)
    (hg : ∀ j ≤ K, p*v j ≤ (S.card-(j:ℝ))*w j) :
    p * harvest u f v S ≤ u * ∑ i ∈ S, harvest u f w (S.erase i) := by
  rw [harvest_drop]
  simp only [harvest,invert,select,mul_sum]
  refine sum_le_sum fun A ha => ?_
  by_cases hh : A.card ≤ K
  · rw [mul_left_comm p,← mul_assoc p]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hg _ hh)
      (hf _ (mem_powerset.mp ha) hh)) (pow_nonneg hu _)
  rw [(hv _).2 (lt_of_not_ge hh),(hw _).2 (lt_of_not_ge hh)]
  simp

theorem harvest_step (hu : 0 ≤ u) (hp : 0 < p) (hv : EndsAt K v) (hw : EndsAt K w)
    (hf : ∀ A ⊆ S, A.card ≤ K → 0 ≤ Zp u f A)
    (hg : ∀ j ≤ K, p*v j ≤ (S.card-(j:ℝ))*w j)
    (hd : u * ∑ i ∈ S, f (S.erase i) ≤ p*f S)
    (hi : ∀ i ∈ S, harvest u f w (S.erase i) ≤ f (S.erase i)) :
    harvest u f v S ≤ f S :=
  le_of_mul_le_mul_left ((shift_harvest hu hv hw hf hg).trans
    ((mul_le_mul_of_nonneg_left (sum_le_sum hi) hu).trans hd)) hp

end QXY.Polar
