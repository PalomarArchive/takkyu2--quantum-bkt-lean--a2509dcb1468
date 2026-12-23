module

public import QXY.TrioCount
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! An elementary remainder bound after 15 Poisson terms. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Pulse

open QXY.Ray Filter Topology

variable {j k : ℕ}

theorem term_pos (j k : ℕ) : 0 < table.term j k := by
  rw [Sheet.term,table_rate]
  unfold poisson
  positivity

theorem term_ratio (hk : 14 ≤ k) : 2 * table.term j (k+1) ≤ table.term j k := by
  have hl : (14:ℝ) ≤ k := by exact_mod_cast hk
  have hh : 18 ≤ ((j:ℝ)+(k+1))*(k+1) := by
    nlinarith [Nat.cast_nonneg (α:=ℝ) j,mul_nonneg (Nat.cast_nonneg (α:=ℝ) j)
      (Nat.cast_nonneg (α:=ℝ) k)]
  have ht := table.term_step j k
  rw [table_rate] at ht
  linarith only [mul_le_mul_of_nonneg_left hh (term_pos j (k+1)).le,ht]

theorem trunc_extra (hk : 14 ≤ k) :
    table.prefixSum j k + table.term j k ≤ table.prefixSum j 14 + table.term j 14 := by
  induction k, hk using Nat.le_induction with
  | base => exact le_rfl
  | succ k hk ih =>
    rw [Sheet.prefixSum,sum_range_succ,← Sheet.prefixSum]
    linarith [term_ratio (j := j) hk]

theorem reference_le (j : ℕ) : reference j ≤ table.prefixSum j 14 + table.term j 14 := by
  have h := (reference_series j).tendsto_sum_nat
  refine le_of_tendsto h ?_
  filter_upwards [eventually_gt_atTop (14:ℕ)] with k hk
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  refine le_trans (b := table.prefixSum j i) ?_
    ((le_add_of_nonneg_right (term_pos ..).le).trans (trunc_extra (by omega)))
  unfold Sheet.prefixSum Sheet.term
  rw [table_rate]
  exact sum_le_sum fun k _ => mul_le_mul (three_le (j+k)) (three_le k)
    (three_pos _).le ((three_pos _).le.trans (three_le _))

end QXY.Pulse
