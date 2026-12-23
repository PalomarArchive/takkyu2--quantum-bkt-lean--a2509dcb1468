module

public import QXY.ClockKernel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Uniform curvature at all source currents, including currents far outside the central range. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Ray

structure Wide (t ε : ℝ) : Prop where
  pos : 0 < t
  nn : 0 ≤ ε
  weak : 16*ε ≤ softness
  strong : 6 ≤ softness^2*t

theorem soft_le : softness ≤ 1 := by
  unfold softness
  linarith [rare_small]

variable {t ε : ℝ}

theorem Wide.base (h : Wide t ε) : 1+softness/2 ≤ (1+softness)*Real.exp (-2*ε) := by
  have h₁ : 1-softness/8 ≤ Real.exp (-2*ε) := by linarith [Real.add_one_le_exp (-2*ε),h.weak]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h₁ (add_nonneg zero_le_one soft_pos.le))
  nlinarith [soft_le,soft_pos]

theorem Wide.tail (h : Wide t ε) (k : ℕ) (hk : 2 ≤ ((k:ℝ)+1)*softness) :
    damp t ε (k+1)^2 ≤ (1+softness)*(damp t ε k*damp t ε (k+2)) := by
  have hm := mul_le_mul_of_nonneg_left h.base (show 0 ≤ (k:ℝ)+1 by positivity)
  have hl : (k:ℝ)+2 ≤ (1+softness)*(((k:ℝ)+1)*Real.exp (-2*ε)) := by linarith
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < (k:ℝ)+2 by positivity)
  rw [mul_left_comm _ (1+softness),damp_ratio,← mul_assoc (1+softness)]
  exact mul_le_mul_of_nonneg_right hl (sq_nonneg _)

theorem Wide.head (h : Wide t ε) (k : ℕ) (hk : (k:ℝ)*softness < 2) :
    damp t ε k ≤ softness*damp t ε (k+1) := by
  have h₁ : 1/2 ≤ Real.exp (-ε*(2*k+1)) := by
    have hg := mul_le_mul_of_nonneg_left h.weak (show 0 ≤ 2*(k:ℝ)+1 by positivity)
    linarith [Real.add_one_le_exp (-ε*(2*k+1)),soft_le]
  have h₂ : (k:ℝ)+1 ≤ softness*(t * Real.exp (-ε*(2*k+1))) := by
    apply le_of_mul_le_mul_left _ soft_pos
    have hh := mul_le_mul_of_nonneg_left h₁ (show 0 ≤ softness^2*t from le_trans
      (by norm_num) h.strong)
    linarith [h.strong,soft_le]
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < (k:ℝ)+1 by positivity)
  rw [mul_left_comm _ softness,damp_step,← mul_assoc softness]
  exact mul_le_mul_of_nonneg_right h₂ (damp_pos h.pos _ _).le

theorem Wide.broad (h : Wide t ε) : Broad (onInt (damp t ε)) := by
  intro u hu
  obtain ⟨k,rfl⟩ : ∃ k : ℕ, u = k := ⟨u.toNat,by omega⟩
  by_cases hk : (k:ℝ)*softness < 2
  · right
    intro v hv he
    obtain ⟨l,rfl⟩ : ∃ l : ℕ, v = l := ⟨v.toNat,by omega⟩
    have hl := lt_of_le_of_lt (mul_le_mul_of_nonneg_right
      (show (l:ℝ) ≤ k by exact_mod_cast he) soft_pos.le) hk
    rw [← Nat.cast_add_one,← Nat.cast_add_one]
    simp only [onInt_nat]
    rw [← mul_assoc]
    exact mul_le_mul (h.head k hk)
      ((h.head l hl).trans (mul_le_of_le_one_left (damp_pos h.pos _ _).le soft_le))
      (damp_pos h.pos _ _).le (mul_nonneg soft_pos.le (damp_pos h.pos _ _).le)
  left
  cases k with
  | zero => norm_num at hk
  | succ k =>
    rw [Nat.cast_succ,add_sub_cancel_right,← Nat.cast_add_one,← Nat.cast_add_one]
    simp only [onInt_nat]
    exact h.tail k (by push_cast at hk; linarith)

def potential (t ε : ℝ) := interpolateLog (difference (onInt (damp t ε)))

theorem Wide.soft (h : Wide t ε) : Soft (potential t ε) :=
  interpolateLog_soft (difference_gentle (damp_law h.pos h.nn) h.broad)

theorem Wide.kernel (h : Wide t ε) (j : ℤ) :
    Real.exp (potential t ε j) = difference (onInt (damp t ε)) j := by
  rw [potential,interpolateLog_at,Real.exp_log ((damp_law h.pos h.nn).difference_pos j)]

end QXY.Ray
