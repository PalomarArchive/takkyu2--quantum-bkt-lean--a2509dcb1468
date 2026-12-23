module

public import QXY.PochhammerCheck
public import QXY.Voucher
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The finite certificate covers all cardinalities at which a partially inverted face can lose positivity. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Polar

variable {k j N K r : ℕ}

theorem slope_choose (h : 53 ≤ j) (hl : j ≤ 122) :
    (3*j-105).choose 50 * Nat.choose 123 50 ≤ j.choose 50 * Nat.choose 266 50 := by
  have hh := slope_ok ⟨j-53,by omega⟩
  change checkSlope (j-53+53) at hh
  rw [Nat.sub_add_cancel h] at hh
  simp only [checkSlope,Nat.descFactorial_eq_factorial_mul_choose,mul_mul_mul_comm
    (Nat.factorial 50) _ (Nat.factorial 50)] at hh
  exact Nat.le_of_mul_le_mul_left hh (Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _))

def ratioCost (N K r : ℕ) := (N.choose r:ℝ) / (K.choose r:ℝ)

theorem ratio_ge (hr : r ≤ K) (hk : K ≤ N) : 1 ≤ ratioCost N K r :=
  (one_le_div (by exact_mod_cast Nat.choose_pos hr : (0:ℝ) < K.choose r)).mpr
    (by exact_mod_cast Nat.choose_le_choose r hk)

theorem err_paid (hk : r ≤ k) (hr : r ≤ K)
    (h : k.choose r * K.choose r ≤ j.choose r * N.choose r) :
    voucher r (ratioCost N K r) k j = 0 := by
  have ht : (0:ℝ) < k.choose r := by exact_mod_cast Nat.choose_pos hk
  have hu : (0:ℝ) < K.choose r := by exact_mod_cast Nat.choose_pos hr
  apply max_eq_left
  rw [sub_nonpos,err,ratioCost,le_div_iff₀ ht,one_mul,← mul_div_assoc,le_div_iff₀ hu]
  exact_mod_cast h

def claw := voucher 50 (ratioCost 266 123 50)

theorem ratio_50 : 1 ≤ ratioCost 266 123 50 := ratio_ge (by decide) (by decide)

theorem claw_nn (k j : ℕ) : 0 ≤ claw k j := voucher_nonneg ..

theorem claw_anti (k : ℕ) : Antitone (claw k) := voucher_antitone (zero_le_one.trans ratio_50) _ _

theorem claw_lim (hk : 50 ≤ k) (hm : k ≤ 266) (hj : 123 ≤ j) :
    claw k j = 0 := err_paid hk (by decide) (by
  rw [mul_comm (j.choose 50)]
  exact Nat.mul_le_mul (Nat.choose_le_choose _ hm) (Nat.choose_le_choose _ hj))

theorem claw_stop (hk : j ≤ k) (hm : k ≤ 266) (hj : k+105 ≤ 3*j) :
    claw k j = 0 := by
  rcases le_or_gt 123 j with h|h
  · exact claw_lim (by omega) hm h
  refine err_paid (by omega) (by decide) (le_trans ?_ (slope_choose (by omega) (by omega)))
  exact Nat.mul_le_mul_right _ (Nat.choose_le_choose _ (by omega))

end QXY.Polar
