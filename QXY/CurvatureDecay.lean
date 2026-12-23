module

public import QXY.AngleDecay
public import QXY.MomentBound
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Recover the curvature by combining a small real angle with an exponential tail. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY

variable {m n l : ℕ} {M b r J β : ℝ}

theorem cos_small_sq (hM : 0 < M) {x : ℝ} (hx : |x| ≤ M) :
    x ^ 2 ≤ M^2 * (1 - Real.cos (Real.pi/M*x)) := by
  have hy := div_nonneg (abs_nonneg x) hM.le
  have ht := pow_le_pow_left₀ hy (Real.le_sin_mul hy ((div_le_one hM).mpr hx)) 2
  rw [div_pow,sq_abs] at ht
  rw [← Real.cos_abs,abs_mul,abs_of_pos (div_pos Real.pi_pos hM),
    show Real.pi / M * |x| = 2*(Real.pi/2 * (|x|/M)) by ring,
    Real.cos_two_mul',mul_comm (M^2),← div_le_iff₀ (pow_pos hM 2)]
  linarith only [ht,Real.sin_sq_add_cos_sq (Real.pi/2 * (|x|/M)),sq_nonneg
    (Real.sin (Real.pi/2 * (|x|/M)))]

theorem curvature_tail (hM : 0 < M) (x : ℝ) :
    x^2 - M^2 * (1 - Real.cos (Real.pi/M*x)) ≤
      16 * Real.exp (-(M/2)) * Real.exp |x| := by
  rcases le_total |x| M with hx|hx
  · exact (sub_nonpos.mpr (cos_small_sq hM hx)).trans (by positivity)
  refine (sub_le_self _ (mul_nonneg (sq_nonneg _)
    (sub_nonneg.mpr (Real.cos_le_one _)))).trans ?_
  have ht := sq_exp (x/2)
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)] at ht
  rw [mul_assoc,← Real.exp_add]
  linarith only [ht, Real.exp_le_exp.mpr (show |x| / 2 ≤ -(M/2)+|x| by linarith)]

theorem curvature_twist (hJ : 0 < J) (hβ : 0 < β) (hM : 0 < M)
    (m l : ℕ) (i : Bool) :
    U m l J β i * Z m l J β - M^2 * (Z m l J β - twistedZ m l J β i (Real.pi / M)) ≤
      2 * (16 * Real.exp (-(M/2))) * tiltCost m J β * Z m l J β := by
  have hc := (mul_pos hβ hJ).le
  let g (u : List (Arc l)) := moment m (β*J) i u -
    M^2 * (closed m (β*J) u - closed m (β*J) u * oscillation i (Real.pi / M) u)
  refine abs_tilt (g := g) hJ.le hβ.le (by positivity) m i ?_ ?_
  · refine ((moment_sum hc m l i).sub (((closed_sum m l J β).sub
      (angle_sum m l J β i (Real.pi / M))).mul_left (M^2))).congr_fun fun j => ?_
    simp only [g,level,closed,mul_sub,Finset.mul_sum,sum_sub_distrib]
  intro u
  have ht := mul_le_mul_of_nonneg_left (curvature_tail hM (wind i u)) (closed_nn hc m u)
  unfold g moment oscillation
  linarith only [ht]

def curvatureConstant (m : ℕ) (J β r : ℝ) := 16*r^2 + 32*tiltCost m J β

theorem scale_U (hJ : 0 < J) (hβ : 0 < β) (hr : 0 < r) (s : Scale m (β*J) r n l b)
    (i : Bool) :
    U m l J β i ≤ curvatureConstant m J β r * (side l:ℝ)^2 * Real.exp (-r * side l) := by
  have hp := side_pos l
  let M := 2*r*(side l:ℝ)
  have h := curvature_twist hJ hβ (show 0 < M by unfold M; positivity) m l i
  have he := mul_le_mul_of_nonneg_left (twist_small hJ hβ s i (Real.pi/M)) (sq_nonneg M)
  rw [show -(M/2) = -r*side l by unfold M; ring] at h
  have hl : 1 ≤ (side l:ℝ)^2 := one_le_pow₀ (by exact_mod_cast (show 1 ≤ side l by unfold side; omega))
  apply le_of_mul_le_mul_right _ (Z_pos hJ.le hβ.le m l)
  have ht := mul_le_mul_of_nonneg_left hl (mul_nonneg (mul_nonneg (tiltCost_pos m J β).le
    (Real.exp_pos (-r*side l)).le) (Z_pos hJ.le hβ.le m l).le)
  unfold curvatureConstant
  unfold M at h he
  linarith only [h,he,ht]

end QXY
