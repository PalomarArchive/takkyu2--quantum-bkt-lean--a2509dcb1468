module

public import QXY.FactorialTail
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Order statistics turn arbitrary distinct times into the full interval of integer ranks. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Polar

open QXY.Mark

variable {I : Type} {F : Mark.Field I} {S T : Finset I} {e t : I → ℝ}

variable {i j : I}

theorem rank_size (h : Set.InjOn t S) (hi : i ∈ S) :
    (prior t S i).card + (nextSet t S i).card + 1 = S.card := by
  have hd : Disjoint (prior t S i) (nextSet t S i) := disjoint_left.mpr
    fun _ ha hb => ((mem_filter.mp ha).2).not_gt (mem_filter.mp hb).2
  rw [← card_union_of_disjoint hd,prior_next h hi,card_erase_add_one hi]

theorem rank_lt (hi : i ∈ S) (ht : t i < t j) :
    (prior t S i).card < (prior t S j).card := by
  refine card_lt_card ⟨?_,?_⟩
  · exact fun _ h => mem_filter.mpr ⟨(mem_filter.mp h).1,(mem_filter.mp h).2.trans ht⟩
  intro h
  have he := h (show i ∈ prior t S j from mem_filter.mpr ⟨hi,ht⟩)
  exact (mem_filter.mp he).2.false

theorem rank_inj (h : Set.InjOn t S) :
    Set.InjOn (fun i => (prior t S i).card) S := by
  intro i hi j hj he
  rcases lt_trichotomy (t i) (t j) with hv|hv|hv
  · exact False.elim ((rank_lt hi hv).ne he)
  · exact h hi hj hv
  exact False.elim ((rank_lt hj hv).ne he.symm)

theorem rank_prod (h : Set.InjOn t S) (g : ℕ → ℝ) :
    ∏ i ∈ S, g (prior t S i).card = ∏ k ∈ range S.card, g k := by
  have he : S.image (fun i => (prior t S i).card) = range S.card := by
    refine eq_of_subset_of_card_le ?_ (by rw [card_image_of_injOn (rank_inj h),card_range])
    intro k hk
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hk
    rw [mem_range]
    have := rank_size h hi
    omega
  rw [← he,prod_image (rank_inj h)]

theorem next_eq (t : I → ℝ) (S : Finset I) (i : I) :
    nextSet t S i = prior (-t) S i := by
  ext j
  simp [nextSet,prior]

theorem Chronology.read (a : Chronology F S t e) (hi : i ∈ S) :
    F.atHop i S =
      F.c-F.h*totalSign e S+F.h*(2*totalSign e (prior t S i)+e i) := by
  have h₁ : (∑ j ∈ prior t S i, F.a i j) = F.h*totalSign e (prior t S i) := by
    rw [totalSign,mul_sum]
    exact sum_congr rfl fun j hj => (a.early i hi j (mem_filter.mp hj).1 (mem_filter.mp hj).2).1
  have h₂ : (∑ j ∈ nextSet t S i, F.a i j) = -F.h*totalSign e (nextSet t S i) := by
    rw [totalSign,mul_sum]
    exact sum_congr rfl fun j hj => (a.early j (mem_filter.mp hj).1 i hi (mem_filter.mp hj).2).2
  rw [Mark.Field.atHop,← add_sum_erase _ _ hi,F.zero,sum_earlier _ a.ht hi,
    h₁,h₂,sign_parts a.ht hi]
  ring

theorem Chronology.near_end (a : Chronology F S t e) (h : F.h ≤ 1/1400)
    (hv : |F.c-F.h*totalSign e S| ≤ 27/100) (hi : i ∈ S) :
    |F.atHop i S| ≤ 27/100 + ((prior t S i).card+1:ℝ)/700 := by
  have ht := (a.signs.restrict (filter_subset (fun j => t j < t i) S)).bound
  change |totalSign e (prior t S i)| ≤ ((prior t S i).card:ℝ) at ht
  have he : |e i| ≤ 1 := by rcases a.signs.all i hi with he|he <;> simp [he]
  rw [a.read hi]
  refine (abs_add_le ..).trans (add_le_add hv ?_)
  rw [abs_mul,abs_of_pos a.hp]
  refine (mul_le_mul_of_nonneg_right h (abs_nonneg _)).trans ?_
  have hh := abs_add_le (2*totalSign e (prior t S i)) (e i)
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at hh
  linarith only [ht,he,hh]

end QXY.Polar
