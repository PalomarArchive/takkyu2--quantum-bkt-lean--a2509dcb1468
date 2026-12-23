module

public import QXY.Conserved
import Mathlib.Tactic.Linarith

/-! A skew current is half a difference of planar insertions. The sum of
the same two four-point traces has a fixed sign by charge selection. -/

@[expose] public section
noncomputable section

open Classical Matrix

namespace QXY

variable {m n : ℕ} {c d : ℝ}

def current (m : ℕ) (x y : Site n) := pair m x y - pair m y x

theorem sx_slot (m : ℕ) (x : Site n) :
    sx m x = atSlot x (plus m + (plus m)ᵀ) := by
  rw [sx,raise_tensor,lower_tensor,map_add]
  rfl

theorem sr_slot (m : ℕ) (x : Site n) :
    sr m x = atSlot x (plus m - (plus m)ᵀ) := by
  rw [sr,raise_tensor,lower_tensor,map_sub]
  rfl

theorem xr_comm (m : ℕ) {x y : Site n} (h : x ≠ y) :
    sx m x * sr m y = sr m y * sx m x := by
  rw [sx_slot,sr_slot]
  exact slot_comm h _ _

theorem xx_comm (m : ℕ) (x y : Site n) : sx m x * sx m y = sx m y * sx m x := by
  by_cases h : x = y
  · rw [h]
  rw [sx_slot,sx_slot]
  exact slot_comm h _ _

theorem current_double (m : ℕ) {x y : Site n} (h : x ≠ y) :
    current m x y + current m x y = sr m x * sx m y - sx m x * sr m y := by
  simp only [current,pair,sr,sx,sub_mul,mul_sub,add_mul,mul_add,ladder_comm m h]
  abel

theorem xr_plus (m : ℕ) (x y : Site n) :
    sx m x * sr m y + sr m x * sx m y =
      (raise m x * raise m y - lower m x * lower m y) +
      (raise m x * raise m y - lower m x * lower m y) := by
  simp only [sr,sx,sub_mul,mul_sub,add_mul,mul_add]
  abel

theorem xr_raising (hc : 0 ≤ c) (hd : 0 ≤ d) (m : ℕ) (x y z w : Site n) :
    timeTrace c d (sx m x * sr m y) (raise m z * raise m w) ≤ 0 := by
  have ha := (raise_grade m z).mul (raise_grade m w)
  rw [sx,sr,add_mul,mul_sub,mul_sub,time_add_left,time_sub_left,time_sub_left,
    time_zero c d ((raise_grade m x).mul (raise_grade m y)) ha (by decide),
    time_zero c d ((raise_grade m x).mul (lower_grade m y)) ha (by decide),
    time_zero c d ((lower_grade m x).mul (raise_grade m y)) ha (by decide)]
  simp only [sub_zero,zero_add,zero_sub,neg_nonpos]
  exact time_nn hc hd ((raise_nn m x).transpose.mul (raise_nn m y).transpose)
    ((raise_nn m z).mul (raise_nn m w))

theorem xr_lowering (hc : 0 ≤ c) (hd : 0 ≤ d) (m : ℕ) (x y z w : Site n) :
    0 ≤ timeTrace c d (sx m x * sr m y) (lower m z * lower m w) := by
  have ha := (lower_grade m z).mul (lower_grade m w)
  rw [sx,sr,add_mul,mul_sub,mul_sub,time_add_left,time_sub_left,time_sub_left,
    time_zero c d ((lower_grade m x).mul (lower_grade m y)) ha (by decide),
    time_zero c d ((raise_grade m x).mul (lower_grade m y)) ha (by decide),
    time_zero c d ((lower_grade m x).mul (raise_grade m y)) ha (by decide)]
  simp only [sub_zero,add_zero]
  exact time_nn hc hd ((raise_nn m x).mul (raise_nn m y))
    ((raise_nn m z).transpose.mul (raise_nn m w).transpose)

theorem xr_four_sum (hc : 0 ≤ c) (hd : 0 ≤ d) (m : ℕ) (x y z w : Site n) :
    timeTrace c d (sx m x * sr m y) (sx m z * sr m w) +
      timeTrace c d (sx m x * sr m y) (sr m z * sx m w) ≤ 0 := by
  rw [← time_add_right,xr_plus,time_add_right,time_sub_right]
  linarith only [xr_raising hc hd m x y z w,xr_lowering hc hd m x y z w]

end QXY
