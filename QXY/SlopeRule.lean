module

public import QXY.BinomialIncome
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A uniform falling-factorial barrier for any affine stopping line. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Polar

variable {k j K N r s : ℕ} {y W : ℝ}

theorem descending_cmp (hr : r ≤ k) (hj : r ≤ j) (hK : r ≤ K) (hN : r ≤ N)
    (h : ∀ s < r, (k-s)*(K-s) ≤ (j-s)*(N-s)) :
    k.choose r*K.choose r ≤ j.choose r*N.choose r := by
  have hd : k.descFactorial r*K.descFactorial r ≤ j.descFactorial r*N.descFactorial r := by
    induction r with
    | zero => simp
    | succ r ih =>
      simp only [Nat.descFactorial_succ]
      rw [mul_mul_mul_comm,mul_mul_mul_comm (j-r)]
      exact Nat.mul_le_mul (h r (by omega)) (ih (by omega) (by omega) (by omega)
        (by omega) fun _ hs => h _ (by omega))
  simp only [Nat.descFactorial_eq_factorial_mul_choose,mul_mul_mul_comm
    r.factorial _ r.factorial] at hd
  exact Nat.le_of_mul_le_mul_left hd (Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _))

theorem line_comparison {j k n p s : ℝ} (hy : 1 ≤ y)
    (hs : (y-1)*s ≤ W-n) (hk : k ≤ n) (hp : y*p ≤ W)
    (hj : k + W-n ≤ y*j) (ht : s ≤ k) :
    (k-s)*(p-s) ≤ (j-s)*(n-s) := by
  apply le_of_mul_le_mul_left _ (zero_lt_one.trans_le hy)
  linarith only [mul_le_mul_of_nonneg_right hp (sub_nonneg.mpr ht),
    mul_le_mul_of_nonneg_right hj (sub_nonneg.mpr (ht.trans hk)),
    mul_le_mul_of_nonneg_right hs (sub_nonneg.mpr hk)]

theorem line_stop (hy : 2 ≤ y) (hk : k ≤ N) (hj : j ≤ k)
    (hp : y*K ≤ W) (hr : (y-1)*r ≤ W-N) (hl : r ≤ K) (hu : K ≤ N)
    (hb : (k:ℝ)+W-N ≤ y*j) :
    voucher r (ratioCost N K r) k j = 0 := by
  have ht : (j:ℝ) ≤ k := by exact_mod_cast hj
  have h : r ≤ j := by
    have : (r:ℝ) ≤ j := by
      apply le_of_mul_le_mul_left _ (show 0 < y-1 by linarith)
      linarith
    exact_mod_cast this
  refine err_paid (h.trans hj) hl (descending_cmp (h.trans hj) h hl (hl.trans hu) fun s hs => ?_)
  have hd : (s:ℝ) ≤ j := by exact_mod_cast hs.le.trans h
  have ha := line_comparison (by linarith : 1 ≤ y)
    ((mul_le_mul_of_nonneg_left (show (s:ℝ) ≤ r by exact_mod_cast hs.le)
      (by linarith : 0 ≤ y-1)).trans hr) (by exact_mod_cast hk : (k:ℝ) ≤ N)
    hp hb (hd.trans ht)
  rw [← Nat.cast_sub (hs.le.trans (h.trans hj)),← Nat.cast_sub (hs.le.trans hl),
    ← Nat.cast_sub (hs.le.trans h),← Nat.cast_sub (hs.le.trans (hl.trans hu))] at ha
  exact_mod_cast ha

end QXY.Polar
