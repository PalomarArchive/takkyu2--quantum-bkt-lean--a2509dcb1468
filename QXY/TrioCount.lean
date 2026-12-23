module

public import QXY.ReadCurve
public import QXY.RatesThree
public import QXY.NetLaw
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Reserve for chronological staggering at rate three. The count law is unchanged up to 62. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Pulse

open QXY.Ray

def reserve (k : ℕ) := penalty (2/25) (k-62)

def three (k : ℕ) := poisson 3 k * reserve k

def reference := difference (onInt three)

theorem reserve_one {k : ℕ} (hk : k ≤ 62) : reserve k = 1 := by
  simp [reserve,penalty,Nat.sub_eq_zero_of_le hk]

theorem three_pos (k : ℕ) : 0 < three k := by unfold three reserve penalty poisson; positivity

theorem three_le (k : ℕ) : three k ≤ poisson 3 k :=
  mul_le_of_le_one_right (by unfold poisson; positivity) (penalty_le (by norm_num) _)

theorem three_weight : Weight three :=
  ⟨fun k => (three_pos k).le, Summable.of_nonneg_of_le (fun k => (three_pos k).le)
    three_le (Real.summable_pow_div_factorial 3)⟩

theorem three_law : CountLaw (onInt three) := by
  refine ⟨(onInt_sum three_weight.sum.hasSum).summable,
    fun _ h => ite_eq_right (not_le.mpr h),fun i hi => ?_⟩
  rw [onInt,ite_eq_left hi]
  exact three_pos _

theorem reference_pos (j : ℤ) : 0 < reference j := three_law.difference_pos j

theorem reference_series (j : ℕ) :
    HasSum (fun k => three (j+k) * three k) (reference j) := by
  have hi : Function.Injective (fun k : ℕ => (k:ℤ)) := Int.ofNat_injective
  have h := three_law.pair_sum j
  refine ((hi.hasSum_iff ?_).mpr h).congr_fun fun k => ?_
  · intro i he
    have ht : i < 0 := by
      by_contra! hn
      exact he ⟨i.toNat,Int.toNat_of_nonneg hn⟩
    rw [pairWt,three_law.off i ht,mul_zero]
  change three (j+k) * three k = onInt three ((k:ℤ)+j) * onInt three k
  rw [← Nat.cast_add,onInt_nat,onInt_nat,Nat.add_comm]

theorem three_zero : three 0 = 1 := by simp [three,poisson,reserve_one]

theorem three_lower (j : ℕ) : three j ≤ reference j := by
  simpa only [Nat.add_zero,three_zero,mul_one] using
    (reference_series j).summable.le_tsum 0 (fun _ _ => mul_nonneg (three_pos _).le (three_pos _).le)
      |>.trans_eq (reference_series j).tsum_eq

theorem truncated_le {j : ℕ} (hj : j ≤ 48) : table.prefixSum j 14 ≤ reference j := by
  rw [Sheet.prefixSum,← (reference_series j).tsum_eq]
  refine le_trans (b := ∑ k ∈ range (14+1), three (j+k) * three k) ?_
    ((reference_series j).summable.sum_le_tsum _ fun _ _ =>
      mul_nonneg (three_pos _).le (three_pos _).le)
  refine sum_le_sum fun k hk => ?_
  rw [mem_range] at hk
  rw [Sheet.term,table_rate,three,three,reserve_one (by omega),reserve_one (by omega),mul_one,mul_one]

end QXY.Pulse
