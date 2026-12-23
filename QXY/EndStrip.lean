module

public import QXY.ClockRanks
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Seven consecutive rank intervals improve the uniform lower bound near each endpoint. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Polar

def supplement (k : ℕ) : ℝ :=
  if k < 50 then 939/1000 / (7/12) else
  if k < 100 then 910/1000 / (7/12) else
  if k < 150 then 874/1000 / (7/12) else
  if k < 200 then 831/1000 / (7/12) else
  if k < 250 then 778/1000 / (7/12) else
  if k < 300 then 715/1000 / (7/12) else
  if k < 350 then 638/1000 / (7/12) else 1

def firstBlocks : ℝ :=
  (939/1000 / (7/12)) *
  (910/1000 / (7/12)) *
  (874/1000 / (7/12)) *
  (831/1000 / (7/12)) *
  (778/1000 / (7/12)) *
  (715/1000 / (7/12)) *
  (638/1000 / (7/12))

theorem supplement_nn (k : ℕ) : 0 ≤ supplement k := by
  unfold supplement
  split_ifs <;> norm_num

theorem supplement_one {k : ℕ} (h : 350 ≤ k) : supplement k = 1 := by
  unfold supplement
  split_ifs <;> first | rfl | omega

theorem supplement_bound {x : ℝ} {k : ℕ} (hx : |x| ≤ 81/100)
    (hv : |x| ≤ 27/100+((k:ℝ)+1)/700) :
    7/12*supplement k ≤ Real.sqrt (1-x^2) := by
  apply Real.le_sqrt_of_sq_le
  rw [← sq_abs x]
  unfold supplement
  split_ifs
  · have ht : (k:ℝ)+1 ≤ 50 := by exact_mod_cast (show k+1 ≤ 50 by omega)
    have he := pow_le_pow_left₀ (abs_nonneg x)
      (show |x| ≤ 27/100+50/700 by linarith) 2
    linarith only [he]
  · have ht : (k:ℝ)+1 ≤ 100 := by exact_mod_cast (show k+1 ≤ 100 by omega)
    have he := pow_le_pow_left₀ (abs_nonneg x)
      (show |x| ≤ 27/100+100/700 by linarith) 2
    linarith only [he]
  · have ht : (k:ℝ)+1 ≤ 150 := by exact_mod_cast (show k+1 ≤ 150 by omega)
    have he := pow_le_pow_left₀ (abs_nonneg x)
      (show |x| ≤ 27/100+150/700 by linarith) 2
    linarith only [he]
  · have ht : (k:ℝ)+1 ≤ 200 := by exact_mod_cast (show k+1 ≤ 200 by omega)
    have he := pow_le_pow_left₀ (abs_nonneg x)
      (show |x| ≤ 27/100+200/700 by linarith) 2
    linarith only [he]
  · have ht : (k:ℝ)+1 ≤ 250 := by exact_mod_cast (show k+1 ≤ 250 by omega)
    have he := pow_le_pow_left₀ (abs_nonneg x)
      (show |x| ≤ 27/100+250/700 by linarith) 2
    linarith only [he]
  · have ht : (k:ℝ)+1 ≤ 300 := by exact_mod_cast (show k+1 ≤ 300 by omega)
    have he := pow_le_pow_left₀ (abs_nonneg x)
      (show |x| ≤ 27/100+300/700 by linarith) 2
    linarith only [he]
  · have ht : (k:ℝ)+1 ≤ 350 := by exact_mod_cast (show k+1 ≤ 350 by omega)
    have he := pow_le_pow_left₀ (abs_nonneg x)
      (show |x| ≤ 27/100+350/700 by linarith) 2
    linarith only [he]
  linarith only [pow_le_pow_left₀ (abs_nonneg x) hx 2]

theorem prod_more {t k : ℕ} {a : ℝ} (h : ∀ j < k, supplement (t+j) = a) :
    ∏ j ∈ range (t+k), supplement j = (∏ j ∈ range t, supplement j)*a^k := by
  rw [prod_range_add]
  congr 1
  exact (prod_congr rfl fun j hj => h _ (mem_range.mp hj)).trans (by rw [prod_const,card_range])

theorem supplement_product {k : ℕ} (h : 350 ≤ k) :
    ∏ j ∈ range k, supplement j = firstBlocks^50 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [prod_more (a:=1) (fun j _ => supplement_one (by omega)),one_pow,mul_one]
  have h0 : ∀ j < 50, supplement (0+j) = 939/1000 / (7/12) := by
    intro j hj
    unfold supplement
    split_ifs <;> first | rfl | omega
  have h1 : ∀ j < 50, supplement (50+j) = 910/1000 / (7/12) := by
    intro j hj
    unfold supplement
    split_ifs <;> first | rfl | omega
  have h2 : ∀ j < 50, supplement (100+j) = 874/1000 / (7/12) := by
    intro j hj
    unfold supplement
    split_ifs <;> first | rfl | omega
  have h3 : ∀ j < 50, supplement (150+j) = 831/1000 / (7/12) := by
    intro j hj
    unfold supplement
    split_ifs <;> first | rfl | omega
  have h4 : ∀ j < 50, supplement (200+j) = 778/1000 / (7/12) := by
    intro j hj
    unfold supplement
    split_ifs <;> first | rfl | omega
  have h5 : ∀ j < 50, supplement (250+j) = 715/1000 / (7/12) := by
    intro j hj
    unfold supplement
    split_ifs <;> first | rfl | omega
  have h6 : ∀ j < 50, supplement (300+j) = 638/1000 / (7/12) := by
    intro j hj
    unfold supplement
    split_ifs <;> first | rfl | omega
  rw [show 350 = 300+50 by rfl,prod_more h6]
  rw [show 300 = 250+50 by rfl,prod_more h5]
  rw [show 250 = 200+50 by rfl,prod_more h4]
  rw [show 200 = 150+50 by rfl,prod_more h3]
  rw [show 150 = 100+50 by rfl,prod_more h2]
  rw [show 100 = 50+50 by rfl,prod_more h1]
  rw [show 50 = 0+50 by rfl,prod_more h0]
  simp only [range_zero,prod_empty,one_mul,firstBlocks,mul_pow]

end QXY.Polar
