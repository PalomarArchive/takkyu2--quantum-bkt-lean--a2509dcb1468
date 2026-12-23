module

public import QXY.Moments
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Comparison of the quarter-turn deficit with the exact curvature. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY

variable {n : ℕ} {J β : ℝ}

def loss (m : ℕ) (c : ℝ) (i : Bool) (u : List (Arc n)) : ℝ :=
  closed m c u * (1 - oscillation i (Real.pi / 2) u)

theorem loss_sum (m n : ℕ) (hJ : 0 ≤ J) (hβ : 0 ≤ β) (i : Bool) :
    HasSum (fun l => level (n := n) l (loss m (β * J) i))
      (D m n J β i * Z m n J β) := by
  rw [D, sub_mul, one_mul, div_mul_cancel₀ _ (Z_pos hJ hβ m n).ne']
  refine ((closed_sum m n J β).sub (angle_sum m n J β i (Real.pi / 2))).congr_fun fun l => ?_
  simp only [level, loss, closed, mul_sub, mul_one, sum_sub_distrib]

theorem loss_nn {c : ℝ} (hc : 0 ≤ c) (m : ℕ) (i : Bool) (u : List (Arc n)) :
    0 ≤ loss m c i u :=
  mul_nonneg (closed_nn hc m u) (sub_nonneg.mpr (Real.cos_le_one _))

theorem moment_nn {c : ℝ} (hc : 0 ≤ c) (m : ℕ) (i : Bool) (u : List (Arc n)) :
    0 ≤ moment m c i u := mul_nonneg (closed_nn hc m u) (sq_nonneg _)

theorem quarter_le (z : ℤ) : 1 - Real.cos (Real.pi / 2 * z) ≤ (z : ℝ) ^ 2 := by
  by_cases hz : z = 0
  · simp [hz]
  by_cases hp : z = 1
  · simp [hp]
  by_cases hn : z = -1
  · simp [hn]
  have h : (2 : ℝ) ≤ |(z : ℝ)| := by
    have h' : (2 : ℤ) ≤ |z| := by rw [le_abs]; omega
    exact_mod_cast h'
  have e := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) h 2
  rw [sq_abs] at e
  linarith [Real.neg_one_le_cos (Real.pi / 2 * z)]

theorem D_le_U (hJ : 0 ≤ J) (hβ : 0 ≤ β) (m n : ℕ) (i : Bool) :
    D m n J β i ≤ U m n J β i := by
  apply le_of_mul_le_mul_right _ (Z_pos hJ hβ m n)
  refine hasSum_le (fun l => level_mono (fun u => ?_) l)
    (loss_sum m n hJ hβ i) (moment_sum (mul_nonneg hβ hJ) m n i)
  exact mul_le_mul_of_nonneg_left (quarter_le _) (closed_nn (mul_nonneg hβ hJ) m u)

theorem U_nonneg (hJ : 0 ≤ J) (hβ : 0 ≤ β) (m n : ℕ) (i : Bool) :
    0 ≤ U m n J β i := (D_range hJ hβ m n i).1.trans (D_le_U hJ hβ m n i)

theorem loss_single (hJ : 0 ≤ J) (hβ : 0 ≤ β) (m : ℕ) (i : Bool) (u : List (Arc n)) :
    loss m (β * J) i u ≤ D m n J β i * Z m n J β := by
  have g := loss_sum m n hJ hβ i
  have p := loss_nn (mul_nonneg hβ hJ) (n := n) m i
  exact (level_le p u).trans
    ((g.summable.le_tsum _ fun l _ => level_nn p l).trans_eq g.tsum_eq)

theorem D_pos_of_wind (hJ : 0 < J) (hβ : 0 < β) (m : ℕ) (i : Bool) (u : List (Arc n))
    (hu : wind i u = 1) (ht : 0 < (chain m u).trace) : 0 < D m n J β i := by
  have h := loss_single hJ.le hβ.le m i u
  have w : 0 < loss m (β * J) i u := by
    simp only [loss, closed, bare, wt, factor_const, oscillation, hu, Int.cast_one,
      mul_one, Real.cos_pi_div_two, sub_zero]
    positivity
  exact pos_of_mul_pos_left (w.trans_le h) (Z_pos hJ.le hβ.le m n).le

end QXY
