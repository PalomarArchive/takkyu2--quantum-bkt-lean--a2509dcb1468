module

public import QXY.EarnedLoss
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A binomial moment of a uniformly ordered subset propagates exactly when the last entry is removed. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Polar

open QXY.Mark

variable {j k r : ℕ} {C : ℝ}

def err (r : ℕ) (C : ℝ) (k j : ℕ) : ℝ :=
  (j.choose r:ℝ) * C / (k.choose r:ℝ)

def voucher (r : ℕ) (C : ℝ) (k j : ℕ) : ℝ := max 0 (1-err r C k j)

theorem voucher_nonneg (r : ℕ) (C : ℝ) (k j : ℕ) : 0 ≤ voucher r C k j := le_max_left ..

theorem voucher_small (h : j < r) : voucher r C k j = 1 := by
  simp [voucher,err,Nat.choose_eq_zero_of_lt h]

theorem voucher_le (hc : 0 ≤ C) (k j r : ℕ) : voucher r C k j ≤ 1 := by
  refine max_le zero_le_one (sub_le_self _ ?_)
  unfold err
  positivity

theorem voucher_antitone (hc : 0 ≤ C) (k r : ℕ) : Antitone (voucher r C k) := by
  intro j i h
  refine max_le_max le_rfl (sub_le_sub_left ?_ _)
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (by exact_mod_cast Nat.choose_le_choose r h) hc) (Nat.cast_nonneg _)

theorem choose_down (hr : r ≤ k) (hk : 0 < k) :
    ((k-1).choose r:ℝ) * k = k.choose r * ((k:ℝ)-r) := by
  rw [← Nat.cast_sub hr]
  have he := Nat.choose_mul_succ_eq (k-1) r
  rw [Nat.sub_add_cancel hk] at he
  exact_mod_cast he

theorem err_step (hr : r < k) (hj : r ≤ j) (hp : 0 < r) (C : ℝ) :
    rollStep (err r C (k-1)) k j = k*err r C k j := by
  have ht : (0:ℝ) < k.choose r := by exact_mod_cast Nat.choose_pos hr.le
  have hv : (0:ℝ) < (k-1).choose r := by exact_mod_cast Nat.choose_pos (show r ≤ k-1 by omega)
  unfold rollStep err
  field_simp
  linear_combination
    (C*(k.choose r:ℝ)) * choose_down hj (hp.trans_le hj) -
    (C*(j.choose r:ℝ)) * choose_down hr.le (hp.trans hr)

theorem voucher_step (hr : 0 < r) (hc : 1 ≤ C) (hj : j ≤ k) :
    (k:ℝ)*voucher r C k j ≤ rollStep (voucher r C (k-1)) k j := by
  have hl : 0 ≤ (k:ℝ)-j := sub_nonneg.mpr (by exact_mod_cast hj)
  have ht : 0 ≤ rollStep (voucher r C (k-1)) k j :=
    add_nonneg (mul_nonneg hl (voucher_nonneg ..))
      (mul_nonneg (Nat.cast_nonneg _) (voucher_nonneg ..))
  rcases lt_or_ge j r with h|h
  · rw [voucher_small h,rollStep,voucher_small h,voucher_small (show j-1 < r by omega)]
    exact le_of_eq (by ring)
  rcases (h.trans hj).eq_or_lt with he|he
  · have he' : j = r := by omega
    rw [← he,he',voucher,err,Nat.choose_self,Nat.cast_one,one_mul,div_one,
      max_eq_left (sub_nonpos.mpr hc),mul_zero]
    simpa only [← he,he'] using ht
  rw [voucher,mul_max_of_nonneg _ _ (Nat.cast_nonneg _),mul_zero]
  refine max_le ht ?_
  rw [mul_sub,mul_one,← err_step he h hr]
  unfold rollStep
  have hz (a : ℕ) : 1-err r C (k-1) a ≤ voucher r C (k-1) a := le_max_right ..
  linarith only [mul_le_mul_of_nonneg_left (hz j) hl,
    mul_le_mul_of_nonneg_left (hz (j-1)) (Nat.cast_nonneg (α:=ℝ) j)]

end QXY.Polar
