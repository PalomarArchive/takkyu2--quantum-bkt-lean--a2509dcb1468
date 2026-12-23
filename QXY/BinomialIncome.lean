module

public import QXY.ThreeLine
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! An exponential super-solution for the lost fraction, matched at the last clock by the binomial theorem. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Polar

variable {j k N K r : ℕ}

theorem err_top (hn : r ≤ N) :
    err r (ratioCost N K r) N j = (j.choose r:ℝ) / (K.choose r:ℝ) := by
  have ht : (0:ℝ) < N.choose r := by exact_mod_cast Nat.choose_pos hn
  rw [err,ratioCost,← mul_div_assoc,div_right_comm,mul_div_cancel_right₀ _ ht.ne']

theorem bill_binomial (j r : ℕ) :
    (j.choose r:ℝ)*(4/5)^r ≤ (9/5:ℝ)^j := by
  rcases lt_or_ge j r with h|h
  · rw [Nat.choose_eq_zero_of_lt h,Nat.cast_zero,zero_mul]
    positivity
  rw [show (9/5:ℝ) = 4/5+1 by norm_num,add_pow]
  simp only [one_pow,mul_one]
  rw [mul_comm]
  exact single_le_sum (f:=fun i => (4/5:ℝ)^i*j.choose i) (fun i _ => by positivity)
    (mem_range.mpr (Nat.lt_succ_of_le h))

def debt (b j : ℕ) : ℝ := (3/2)^b * (9/5)^j / 2^99

def residue (b j : ℕ) := max 0 (1-debt b j)

theorem binomial_end (j : ℕ) : residue 0 j ≤ factor j := by
  refine max_le_max le_rfl (sub_le_sub_left ?_ _)
  rw [err_top (by decide),debt,pow_zero,one_mul]
  have hs : (2:ℝ)^99 * 5^50 ≤ (Nat.choose 123 50:ℝ)*4^50 := by exact_mod_cast binom_scale
  have h : (2:ℝ)^99 ≤ (Nat.choose 123 50:ℝ)*(4/5)^50 := by
    rw [div_pow,← mul_div_assoc,le_div_iff₀ (by norm_num)]
    exact hs
  have hc : (0:ℝ) < Nat.choose 123 50 := by exact_mod_cast Nat.choose_pos (by decide : 50 ≤ 123)
  rw [div_le_div_iff₀ hc (by positivity)]
  refine (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)).trans ?_
  rw [mul_left_comm,mul_comm _ (Nat.choose 123 50:ℝ)]
  exact mul_le_mul_of_nonneg_left (bill_binomial j 50) hc.le

theorem debt_high {b : ℕ} (h : 370 ≤ 3*j+b) : 1 ≤ debt b j := by
  rw [debt,le_div_iff₀ (by positivity),one_mul]
  apply le_of_pow_le_pow_left₀ (by decide : (3:ℕ) ≠ 0) (by positivity)
  rw [mul_pow,← pow_mul _ b,← pow_mul _ j,Nat.mul_comm b, pow_mul _ 3 b]
  have hu := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 9/5)
    (by norm_num : (9/5:ℝ) ≤ (3/2)^3) b
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hu (by positivity))
  rw [← pow_add]
  refine le_trans (pow_le_pow_left₀ (by positivity) (by norm_num : (2:ℝ)^99 ≤ (9/5:ℝ)^123) 3) ?_
  rw [← pow_mul]
  exact
    (pow_le_pow_right₀ (by norm_num) (by omega))

end QXY.Polar
