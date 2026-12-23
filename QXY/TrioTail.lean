module

public import QXY.TrioRatio
public import QXY.TrioSeries
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The staggered Poisson law dominates both Gaussian tails beyond the certified rows. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Pulse

open QXY.Ray

def stepCost (j : ℕ) := - (2/25:ℝ) * (2*((j:ℝ)-48)+1)

variable {j : ℕ}

theorem envelope_pos (j : ℕ) : 0 < envelope j := by unfold envelope; positivity

theorem envelope_bound (hj : 48 ≤ j) :
    ((j:ℝ)+1) * envelope j ≤ 3 * Real.exp (stepCost j) := by
  induction j, hj using Nat.le_induction with
  | base =>
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (by norm_num))
    norm_num [stepCost,envelope]
  | succ j hj ih =>
    rw [show stepCost (j+1) = -(4/25) + stepCost j by unfold stepCost; push_cast; ring,
      Real.exp_add, mul_left_comm,show envelope (j+1) = (9/10)^2 * envelope j by
        unfold envelope; rw [show 2*(j+1)+1=2+(2*j+1) by omega,pow_add]; ring]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left ih (Real.exp_pos _).le)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (Real.add_one_le_exp _) (by
      have := envelope_pos j; positivity))
    have hh : 48 ≤ (j:ℝ) := by exact_mod_cast hj
    push_cast
    linarith only [mul_le_mul_of_nonneg_right hh (envelope_pos j).le,envelope_pos j]

theorem reserve_lower (hj : 48 ≤ j) :
    Real.exp (stepCost j) * reserve j ≤ reserve (j+1) := by
  rw [reserve,reserve,penalty,penalty,← Real.exp_add,Real.exp_le_exp,stepCost]
  have hh : 48 ≤ (j:ℝ) := by exact_mod_cast hj
  by_cases hk : 62 ≤ j
  · rw [Nat.cast_sub hk,Nat.cast_sub (by omega)]; push_cast; linarith
  rw [Nat.sub_eq_zero_of_le (by omega),Nat.sub_eq_zero_of_le (by omega)]
  push_cast
  linarith

theorem three_step (hj : 48 ≤ j) : envelope j * three j ≤ three (j+1) := by
  have he : ((j:ℝ)+1)*poisson 3 (j+1) = 3 * poisson 3 j := by
    rw [poisson,poisson,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add_one,pow_succ]
    field_simp
  have hp : 0 < poisson 3 j := by unfold poisson; positivity
  have hg : 0 < reserve j := Real.exp_pos _
  apply le_of_mul_le_mul_left _ (show (0:ℝ)<j+1 by positivity)
  rw [three,three,← mul_assoc ((j:ℝ)+1) (poisson ..),he]
  linarith only [mul_le_mul_of_nonneg_right (envelope_bound hj) (mul_pos hp hg).le,
    mul_le_mul_of_nonneg_left (reserve_lower hj) hp.le]

theorem outside (hj : 48 ≤ j) : table.curve j ≤ three j := by
  induction j, hj using Nat.le_induction with
  | base =>
    rw [three,reserve_one (by decide),mul_one,← table_rate]
    exact table.tail correct (correct.grid 48 le_rfl) le_rfl (table.curve_bounds correct 48).2
  | succ j hj ih =>
    exact (curve_ratio hj).trans
      ((mul_le_mul_of_nonneg_left ih (envelope_pos j).le).trans (three_step hj))

end QXY.Pulse
