module

public import QXY.TrioExtract
public import QXY.SixTails
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! At large currents the Gaussian tail pays for staggering all but forty-two events. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Mark

open QXY.Ray QXY.Pulse

variable {j k : ℕ}

def premium (k : ℕ) := penalty (2/25) (k-48)

def faster (k : ℕ) := poisson 3 k * premium k

theorem premium_one (hk : k ≤ 48) : premium k = 1 := by
  simp [premium,penalty,Nat.sub_eq_zero_of_le hk]

theorem premium_le (k : ℕ) : premium k ≤ reserve k := by
  rw [premium,reserve,penalty,penalty,Real.exp_le_exp]
  have hu : ((k-62:ℕ):ℝ) ≤ ((k-48:ℕ):ℝ) := by exact_mod_cast (by omega : k-62 ≤ k-48)
  linarith only [pow_le_pow_left₀ (Nat.cast_nonneg _) hu 2]

theorem premium_lower (hj : 48 ≤ j) :
    Real.exp (stepCost j) * premium j ≤ premium (j+1) := by
  rw [premium,premium,penalty,penalty,← Real.exp_add,Real.exp_le_exp,stepCost]
  rw [Nat.cast_sub hj,Nat.cast_sub (by omega : 48 ≤ j+1)]
  push_cast
  linarith

theorem faster_step (hj : 48 ≤ j) : envelope j * faster j ≤ faster (j+1) := by
  have he : ((j:ℝ)+1)*poisson 3 (j+1) = 3 * poisson 3 j := by
    rw [poisson,poisson,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add_one,pow_succ]
    field_simp
  have hp : 0 < poisson 3 j := by unfold poisson; positivity
  have hg : 0 < premium j := Real.exp_pos _
  apply le_of_mul_le_mul_left _ (show (0:ℝ)<j+1 by positivity)
  rw [faster,faster,← mul_assoc ((j:ℝ)+1) (poisson ..),he]
  linarith only [mul_le_mul_of_nonneg_right (envelope_bound hj) (mul_pos hp hg).le,
    mul_le_mul_of_nonneg_left (premium_lower hj) hp.le]

theorem beyond_table (hj : 48 ≤ j) : table.curve j ≤ faster j := by
  induction j, hj using Nat.le_induction with
  | base =>
    rw [faster,premium_one (by decide),mul_one,← table_rate]
    exact table.tail correct (correct.grid 48 le_rfl) le_rfl (table.curve_bounds correct 48).2
  | succ j hj ih =>
    exact (curve_ratio hj).trans
      ((mul_le_mul_of_nonneg_left ih (envelope_pos j).le).trans (faster_step hj))


def shareAt (k : ℕ) :=
  if k ≤ 42 then 1 else cushion * if k ≤ 64 then reserve k else premium k

def allot (k : ℕ) := poisson 3 k * shareAt k

theorem shareAt_pos (k : ℕ) : 0 < shareAt k := by
  have h := cushion_pos
  unfold shareAt reserve premium penalty
  split_ifs <;> positivity

theorem shareAt_le (k : ℕ) : shareAt k ≤ reserve k := by
  rw [shareAt]
  split
  · rw [reserve_one (by omega)]
  refine (mul_le_of_le_one_left (by split <;> exact (Real.exp_pos _).le) cushion_le).trans ?_
  split
  · exact le_rfl
  exact premium_le k

theorem allot_pos (k : ℕ) : 0 < allot k :=
  mul_pos (by unfold poisson; positivity) (shareAt_pos k)

theorem allot_le (k : ℕ) : allot k ≤ three k :=
  mul_le_mul_of_nonneg_left (shareAt_le k) (by unfold poisson; positivity)

theorem allot_tail (hj : 48 ≤ j) : cushion*approx j ≤ allot j := by
  rw [approx,Int.cast_natCast,allot,shareAt,ite_eq_right (by omega)]
  refine (mul_le_mul_of_nonneg_left (beyond_table hj) cushion_pos.le).trans ?_
  rw [faster,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (by split <;> first | exact premium_le _ | exact le_rfl) cushion_pos.le)
      (by unfold poisson; positivity)

theorem allot_weight : Weight allot :=
  ⟨fun k => (allot_pos k).le,Summable.of_nonneg_of_le (fun k => (allot_pos k).le)
    allot_le three_weight.sum⟩

end QXY.Mark
