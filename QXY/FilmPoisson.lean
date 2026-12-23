module

public import QXY.FilmPins
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The two independent clear counts have rational rate 212341 over 100000. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Mosaic

open QXY.Ray QXY.Pulse Real

variable {a b c d k l n i j r s : ℕ} {x y z t h u v q : ℝ}

open Filter Topology

def speed : ℝ := 212341/100000

def catalog : Sheet := ⟨212341,100000,0,1,0,1,[],[],0,0⟩

theorem speed_pos : 0 < speed := by norm_num [speed]
theorem speed_cap : speed ≤ 3 := by norm_num [speed]
theorem valid : 0 < catalog.d := by decide

theorem clock_rate : catalog.rate = 212341/100000 := by norm_num [Sheet.rate,catalog]

theorem term_pos (j k : ℕ) : 0 < catalog.term j k := by
  rw [Sheet.term,clock_rate]
  unfold poisson
  positivity

theorem term_ratio (hk : 14 ≤ k) : 2 * catalog.term j (k+1) ≤ catalog.term j k := by
  have hl : (14:ℝ) ≤ k := by exact_mod_cast hk
  have hh : 18 ≤ ((j:ℝ)+(k+1))*(k+1) := by
    nlinarith [Nat.cast_nonneg (α:=ℝ) j,mul_nonneg (Nat.cast_nonneg (α:=ℝ) j)
      (Nat.cast_nonneg (α:=ℝ) k)]
  have ht := catalog.term_step j k
  rw [clock_rate] at ht
  linarith only [mul_le_mul_of_nonneg_left hh (term_pos j (k+1)).le,ht,term_pos j k]

theorem trunc_extra (hk : 14 ≤ k) :
    catalog.prefixSum j k + catalog.term j k ≤ catalog.prefixSum j 14 + catalog.term j 14 := by
  induction k, hk using Nat.le_induction with
  | base => exact le_rfl
  | succ k hk ih =>
    rw [Sheet.prefixSum,sum_range_succ,← Sheet.prefixSum]
    linarith [term_ratio (j := j) hk]


def weighted (k : ℕ) := poisson speed k
theorem weighted_pos (k : ℕ) : 0 < weighted k := by
  have := speed_pos
  unfold weighted poisson; positivity

theorem weighted_law : Weight weighted :=
  ⟨fun _ => (weighted_pos _).le, Real.summable_pow_div_factorial speed⟩

theorem income_le {w : ℝ} (hp : HasSum (fun k => weighted (j+k)*weighted k) w) :
    w ≤ catalog.prefixSum j 14 + catalog.term j 14 := by
  refine le_of_tendsto hp.tendsto_sum_nat ?_
  filter_upwards [eventually_gt_atTop (14:ℕ)] with k hk
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  refine le_trans (b := catalog.prefixSum j i) ?_
    ((le_add_of_nonneg_right (term_pos ..).le).trans (trunc_extra (by omega)))
  unfold Sheet.prefixSum Sheet.term weighted speed
  rw [clock_rate]

end QXY.Mosaic
