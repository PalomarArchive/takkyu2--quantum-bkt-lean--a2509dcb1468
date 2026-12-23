module

public import QXY.Restricted
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Uniform in the twist angle, with the full longitudinal exponent. -/

@[expose] public section
noncomputable section

open Classical Matrix Finset Filter Topology

namespace QXY

variable {m n l : ℕ} {c b r J β : ℝ}

theorem oscillation_cost (x t : ℝ) : x - x * Real.cos t ≤ 2 * |x| := by
  have h : |x * Real.cos t| ≤ |x| := by
    rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
  linarith [le_abs_self x, neg_le_abs (x * Real.cos t)]

theorem square_angle (hc : 0 ≤ c) (s : Scale m c r n l b) (u : ℝ) :
    freeZ m c l l - boxZ m c l l u 0 ≤ 4 * Real.exp (-r * side l) * freeZ m c l l := by
  refine le_trans (b := 2 * (b * Real.exp (-r))^side l) ?_ ?_
  · apply le_of_tendsto ((totalW_limit hc m l l).sub (flux_limit hc m l l u))
    filter_upwards [out_bound hc s] with k hk
    have h₁ := diag_powers_le (outTM_star m l k c) s.even (side_ne_zero _)
      (mul_pos s.pos (Real.exp_pos _)) hk (show side n ≤ side l by linarith only [s.size])
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h₁ (by norm_num : (0:ℝ) ≤ 2))
    rw [totalW,← sum_sub_distrib,Finset.mul_sum]
    refine sum_le_sum fun i _ => ?_
    rw [outTM_pow m l k c (side_ne_zero _)]
    by_cases he : flow i = 0
    · simp [he]
    rw [ite_eq_right he]
    exact (oscillation_cost _ _).trans
      (mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (by norm_num))
  rw [mul_pow,← Real.exp_nat_mul,mul_comm (side l:ℝ)]
  linarith only [mul_le_mul_of_nonneg_right s.long (Real.exp_pos (-r * side l)).le]

theorem twist_small (hJ : 0 < J) (hβ : 0 < β) (s : Scale m (β*J) r n l b)
    (i : Bool) (u : ℝ) :
    Z m l J β - twistedZ m l J β i u ≤ 4 * Real.exp (-r * side l) * Z m l J β := by
  rw [square_free,square_box]
  exact square_angle (mul_pos hβ hJ).le s u

end QXY
