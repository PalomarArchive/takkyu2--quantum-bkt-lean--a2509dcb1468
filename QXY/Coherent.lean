module

public import QXY.TrialEnergy
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The spin coherent state in the equatorial plane, implemented as a binomial rank-one projection. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Rough

open Matrix QXY.Ray

variable {m : ℕ}

def bin (i : Digit m) : ℝ := Nat.choose (m+1) i.val

def denom (m : ℕ) := ∑ i : Digit m, bin i

def amplitude (i : Digit m) := Real.sqrt (bin i)

def coherent (m : ℕ) : LocalOp m := Matrix.of fun i j =>
  amplitude i * amplitude j / denom m

theorem bin_pos (i : Digit m) : 0 < bin i := by
  unfold bin
  exact_mod_cast Nat.choose_pos (by omega : i.val ≤ m+1)

theorem denom_positive (m : ℕ) : 0 < denom m :=
  sum_pos (fun _ _ => bin_pos _) univ_nonempty

theorem amplitude_sq (i : Digit m) : amplitude i ^ 2 = bin i := Real.sq_sqrt (bin_pos _).le

theorem coherent_sym (m : ℕ) : (coherent m).IsSymm := by
  ext i j; simp [coherent,mul_comm]

theorem coherent_trace (m : ℕ) : (coherent m).trace = 1 := by
  simp only [coherent,trace,diag_apply,Matrix.of_apply,← sq,amplitude_sq,← sum_div]
  exact div_self (denom_positive m).ne'

theorem coherent_sq (m : ℕ) : coherent m * coherent m = coherent m := by
  ext i j
  have he (k : Digit m) : coherent m i k * coherent m k j =
      coherent m i j/denom m * bin k := by
    rw [coherent,← amplitude_sq k]
    simp only [Matrix.of_apply]
    ring
  rw [Matrix.mul_apply]
  simp only [he,← mul_sum]
  exact div_mul_cancel₀ _ (denom_positive m).ne'

variable {i j : Digit m}

theorem adjacent_balance (h : j.val = i.val+1) :
    bin j * j.val = bin i * ((m:ℝ)+1-i.val) := by
  unfold bin
  rw [h,show (m:ℝ)+1-i.val = ((m+1-i.val:ℕ):ℝ) by
    rw [Nat.cast_sub (by omega),Nat.cast_add_one]]
  exact_mod_cast Nat.choose_succ_right_eq (m+1) i.val

theorem coherent_step (h : j.val = i.val+1) :
    coherent m i j * plus m j i = bin i*((m:ℝ)+1-i.val)/denom m := by
  have ha : 0 ≤ (m:ℝ)+1-i.val :=
    sub_nonneg.mpr (by exact_mod_cast (show i.val ≤ m+1 by omega))
  rw [coherent,Matrix.of_apply,div_mul_eq_mul_div,plus,Matrix.of_apply,ite_eq_left h]
  refine congrArg (· / denom m) (by
    apply le_antisymm <;> apply le_of_sq_le_sq
    · rw [mul_pow,mul_pow,amplitude_sq,amplitude_sq,Real.sq_sqrt (by positivity)]
      have hh := adjacent_balance h
      rw [h,Nat.cast_add_one] at hh
      exact le_of_eq (by linear_combination bin i * ((m:ℝ)+1-i.val) * hh)
    · exact mul_nonneg (bin_pos i).le ha
    · rw [mul_pow (amplitude i * _),mul_pow (amplitude i),amplitude_sq,
        amplitude_sq,Real.sq_sqrt (by positivity)]
      have hh := adjacent_balance h
      rw [h,Nat.cast_add_one] at hh
      exact le_of_eq (by linear_combination -bin i * ((m:ℝ)+1-i.val) * hh)
    · unfold amplitude; positivity)

end QXY.Rough
