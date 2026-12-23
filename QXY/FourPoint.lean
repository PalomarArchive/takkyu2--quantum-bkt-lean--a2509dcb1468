module

public import QXY.Current
import Mathlib.Tactic.Linarith

/-! Two-time current correlation bound in real planar spin coordinates. -/

@[expose] public section
noncomputable section

open Classical Matrix

namespace QXY

variable {m n : ℕ} {c d A B : ℝ} {x y z w : Site n}

def corr (m : ℕ) (c d : ℝ) (x y : Site n) :=
  timeTrace c d (sx m x) (sx m y) / part m n (c+d)

theorem corr_part (m : ℕ) (c d : ℝ) (x y : Site n) :
    corr m c d x y * part m n (c+d) = timeTrace c d (sx m x) (sx m y) :=
  div_mul_cancel₀ _ (part_pos ..).ne'

theorem corr_nn (hc : 0 ≤ c) (hd : 0 ≤ d) (m : ℕ) (x y : Site n) :
    0 ≤ corr m c d x y :=
  div_nonneg (time_nn hc hd (sx_nn m _) (sx_nn m _)) (part_pos ..).le

theorem corr_rev (m : ℕ) (c d : ℝ) (x y : Site n) :
    corr m c d x y = corr m d c y x := by rw [corr,corr,time_cycle,add_comm c]

theorem crossed_lower (hc : 0 ≤ c) (hd : 0 ≤ d)
    (ha : corr m c d x w ≤ A) (hb : corr m c d y z ≤ B) :
    -(A*B*part m n (c+d)) ≤ timeTrace c d (sx m x * sr m y) (sr m z * sx m w) := by
  have h := ginibre hc hd m x y z w false true
  change timeTrace c d (sx m x) (sx m w) * timeTrace c d (sr m y) (sr m z) ≤
    timeTrace c d (sx m x * sr m y) (sr m z * sx m w) * _ at h
  rw [sr_time,← corr_part,← corr_part] at h
  have hp := part_pos m n (c+d)
  have hq := mul_le_mul ha hb (corr_nn hc hd m _ _) ((corr_nn hc hd m _ _).trans ha)
  apply le_of_mul_le_mul_right _ hp
  linarith only [h,mul_le_mul_of_nonneg_right hq (sq_nonneg (part m n (c+d)))]

theorem xr_current (hc : 0 ≤ c) (hd : 0 ≤ d) (he : z ≠ w)
    (hxz : corr m c d x z ≤ A) (hxw : corr m c d x w ≤ A)
    (hyz : corr m c d y z ≤ B) (hyw : corr m c d y w ≤ B) :
    |timeTrace c d (sx m x * sr m y) (current m z w)| ≤ A*B*part m n (c+d) := by
  have h₁ := crossed_lower hc hd hxw hyz
  have h₂ := crossed_lower hc hd hxz hyw
  rw [← xr_comm m he] at h₂
  have h₃ := xr_four_sum hc hd m x y z w
  have h₄ := time_add_right c d (sx m x * sr m y) (current m z w) (current m z w)
  rw [current_double m he,time_sub_right] at h₄
  rw [abs_le]
  constructor <;> linarith only [h₁,h₂,h₃,h₄]

theorem two_currents (hc : 0 ≤ c) (hd : 0 ≤ d) (hf : x ≠ y) (he : z ≠ w)
    (hxz : corr m c d x z ≤ A) (hxw : corr m c d x w ≤ A)
    (hyz : corr m c d y z ≤ A) (hyw : corr m c d y w ≤ A) :
    |timeTrace c d (current m x y) (current m z w)| ≤ A^2 * part m n (c+d) := by
  obtain ⟨h₁,h₂⟩ := abs_le.mp (xr_current hc hd he hxz hxw hyz hyw)
  obtain ⟨h₃,h₄⟩ := abs_le.mp (xr_current hc hd he hyz hyw hxz hxw)
  have h := time_add_left c d (current m x y) (current m x y) (current m z w)
  rw [current_double m hf,← xr_comm m hf.symm,time_sub_left] at h
  rw [abs_le]
  constructor <;> linarith only [h₁,h₂,h₃,h₄,h]

end QXY
