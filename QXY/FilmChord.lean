module

public import QXY.FilmSpot
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Bound each cell between neighboring samples, using a reflected argument for the lower bound. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Mosaic

open QXY.Ray QXY.Pulse Real

variable {a b c d k l n i j r s : ℕ} {x y z t h u v q : ℝ}

def left (v : ℝ) := (1-v)/2
def right (v : ℝ) := (1+v)/2

theorem small_exp : exp (58/25600) ≤ 401/400 := by
  have h : 0 < exp (-(58/25600)) := exp_pos _
  rw [← neg_neg (58/25600:ℝ),exp_neg,inv_le_iff_one_le_mul₀ h]
  linarith [add_one_le_exp (-(58/25600))]

theorem two_sides (hx : x ≤ 58/25600 + (left v*u+right v*t)) (hv : |v| ≤ 1) :
    exp x ≤ 401/400*(left v*exp u+right v*exp t) := by
  rw [abs_le] at hv
  have hl : 0 ≤ left v := by unfold left; linarith
  have hr : 0 ≤ right v := by unfold right; linarith
  have he := convexOn_exp.2 (Set.mem_univ u) (Set.mem_univ t) hl hr
    (show left v+right v=1 by unfold left right; ring)
  simp only [smul_eq_mul] at he
  exact (exp_le_exp.mpr hx).trans ((exp_add ..).trans_le
    (mul_le_mul small_exp he (exp_pos _).le (by norm_num)))

theorem midpoint_loss (hx : z-58/25600 ≤ (x+y)/2) :
    2*(399/400)*exp z ≤ exp x+exp y := by
  have he := exp_le_exp.mpr hx
  have hh : 399/400 ≤ exp (-(58/25600)) := by linarith [add_one_le_exp (-(58/25600))]
  have hm := convexOn_exp.2 (Set.mem_univ x) (Set.mem_univ y)
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  simp only [smul_eq_mul] at hm
  rw [show 1/2*x+1/2*y=(x+y)/2 by ring] at hm
  rw [sub_eq_add_neg,exp_add] at he
  linarith only [he,hm,mul_le_mul_of_nonneg_left hh (exp_pos z).le]

namespace Dot
variable (o : Dot)

theorem chord (hp : o.Proper) (m : ℝ) (hv : |v| ≤ 1) :
    o.light (m+v/16) ≤
      401/400*(left v*o.light (m-1/16)+right v*o.light (m+1/16)) := by
  unfold light
  rw [mul_left_comm (left v),mul_left_comm (right v),← mul_add,mul_left_comm (401/400)]
  refine mul_le_mul_of_nonneg_left (two_sides ?_ hv) o.mass_nn
  unfold left right
  linarith only [o.damp_le hp,mul_nonneg (o.damp_pos hp).le (sq_nonneg v)]

theorem twin_chord (hp : o.Proper) (m : ℝ) (hv : |v| ≤ 1) :
    2*(399/400)*o.light m ≤ o.light (m+v/16)+o.light (m+(-v)/16) := by
  unfold light
  rw [← mul_add,mul_left_comm]
  refine mul_le_mul_of_nonneg_left (midpoint_loss ?_) o.mass_nn
  have hh := pow_le_pow_left₀ (abs_nonneg _) hv 2
  rw [sq_abs] at hh
  linarith only [mul_le_mul (o.damp_le hp) hh (sq_nonneg _) (by norm_num)]

end Dot

end QXY.Mosaic
