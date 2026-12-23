module

public import QXY.DoubleBox
public import QXY.Threshold
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Compensation for the two partition ratios in a simultaneous doubling. -/

@[expose] public section
noncomputable section

namespace QXY

variable {m n p : ℕ} {c d : ℝ}

def doubleRatio (m : ℕ) (c : ℝ) (n : ℕ) :=
  ratio m c n n * ratio m c n (twice n)

theorem doubleRatio_pos (m : ℕ) (c : ℝ) (n : ℕ) : 0 < doubleRatio m c n :=
  mul_pos (ratio_pos ..) (ratio_pos ..)

theorem product_lower {q q' a y : ℝ} (ha : 1/2 ≤ a) (hq : a ≤ q)
    (hr : (1-y)^2 ≤ q') (hc : q*y ≤ 1-a) :
    (2*a-1)^2 ≤ a * (q*q') := by
  have hp : 0 < q := by linarith
  have h₁ : q + a - 1 ≤ q*(1-y) := by linarith
  have h₂ : (q+a-1)^2 ≤ q^2*q' := by
    refine (pow_le_pow_left₀ (by linarith : 0 ≤ q+a-1) h₁ 2).trans ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left hr (sq_nonneg _)
  have h₃ : 0 ≤ (q-a) * (a*q - (1-a)^2) :=
    mul_nonneg (sub_nonneg.mpr hq) (by nlinarith)
  apply le_of_mul_le_mul_left _ hp
  linarith only [h₃,mul_le_mul_of_nonneg_left h₂ (show 0 ≤ a by linarith)]

theorem doubleRatio_lower (hc : 0 ≤ c) (hd : dropX m c n n ≤ d) (hd' : d ≤ 1/4) :
    (2*(1-d)^2-1)^2 ≤ (1-d)^2 * doubleRatio m c n := by
  have h₁ : (1-d)^2 ≤ (1-dropX m c n n)^2 := by nlinarith
  have he := ratio_cross hc m n n
  rw [dropY_swap,dropY_swap] at he
  exact product_lower (by nlinarith : 1/2 ≤ (1-d)^2)
    (h₁.trans (ratio_lower hc m n n)) (ratio_lower hc m n (twice n))
    (he.trans (sub_le_sub_left h₁ 1))

theorem doubleRatio_alpha (hc : 0 ≤ c) (h : dropX m c n n ≤ alpha) :
    alpha ≤ doubleRatio m c n := by
  have he := doubleRatio_lower hc h (by linarith [alpha_spec.2.1])
  rw [alpha_spec.2.2,mul_comm alpha] at he
  exact le_of_mul_le_mul_left he (by nlinarith [alpha_lt])

theorem doubleRatio_eight (hc : 0 ≤ c) (h : dropX m c n n ≤ 2/25) :
    1/2 ≤ doubleRatio m c n := by
  have he := doubleRatio_lower hc h (by norm_num)
  linarith

theorem ratio_loss_linear (hc : 0 ≤ c) (m n p : ℕ) (u v : ℝ) :
    ratio m c n p * (1 - boxZ m c (twice n) p (2*u) v / freeZ m c (twice n) p) ≤
      2 * (1 - boxZ m c n p u v / freeZ m c n p) := by
  refine (ratio_loss hc m n p u v).trans ?_
  nlinarith [sq_nonneg (1 - boxZ m c n p u v / freeZ m c n p)]

theorem ratio_dropY_linear (hc : 0 ≤ c) (m n p : ℕ) :
    ratio m c n p * dropY m c (twice n) p ≤ 2 * dropY m c n p := by
  simpa only [dropY,mul_zero] using ratio_loss_linear hc m n p 0 (Real.pi/2)

theorem double_loss_linear (hc : 0 ≤ c) (m n : ℕ) (u : ℝ) :
    doubleRatio m c n * (1 - boxZ m c (twice n) (twice n) (2*u) 0 /
      freeZ m c (twice n) (twice n)) ≤ 4 * (1 - boxZ m c n n u 0 / freeZ m c n n) := by
  have h := ratio_loss_linear hc m n (twice n) 0 (2*u)
  rw [mul_zero,boxZ_swap,boxZ_swap m c n,freeZ_swap m c n] at h
  rw [doubleRatio,mul_assoc]
  refine (mul_le_mul_of_nonneg_left h (ratio_pos ..).le).trans ?_
  have he := ratio_loss_linear hc m n n u 0
  linarith

end QXY
