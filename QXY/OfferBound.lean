module

public import QXY.PairedScreen
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The screened net current dominates a constant multiple of the certified mixture. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Mark

open QXY.Ray QXY.Pulse

variable {j k : ℕ}

theorem allot_med (hk : k ≤ 62) : cushion*poisson 3 k ≤ allot k := by
  rw [allot,mul_comm]
  apply mul_le_mul_of_nonneg_left _ (by unfold poisson; positivity)
  rw [shareAt]
  split
  · exact cushion_le
  rw [ite_eq_left (by omega),reserve_one hk,mul_one]

theorem allot_small (hk : k ≤ 42) : allot k = poisson 3 k := by
  rw [allot,shareAt,ite_eq_left hk,mul_one]

theorem netRef_med (hj : j ≤ 48) : cushion*approx j ≤ netRef j := by
  refine (mul_le_mul_of_nonneg_left (upper_scan hj) cushion_pos.le).trans ?_
  rw [Sheet.prefixSum,mul_sum,← (net_series j).tsum_eq]
  refine le_trans (b := ∑ k ∈ range (14+1), pairedCount (j+k,k)) ?_
    ((net_series j).summable.sum_le_tsum _ fun _ _ => paired_nn _)
  refine sum_le_sum fun k hk => ?_
  rw [mem_range] at hk
  have hv : PairOK (j+k) k := Or.inr (Or.inl ⟨by omega,by omega⟩)
  simp only [Sheet.term,table_rate,pairedCount,bit_true hv,mul_one,
    allot_small (show k ≤ 42 by omega),← mul_assoc]
  exact mul_le_mul_of_nonneg_right (allot_med (by omega)) (by unfold poisson; positivity)

def targetMass (j : ℤ) := cushion*approx j
def ration (j : ℤ) := targetMass j / netRef j

theorem target_nn (j : ℤ) : 0 ≤ targetMass j := mul_nonneg cushion_pos.le (approx_nn _)

theorem ration_nn (j : ℤ) : 0 ≤ ration j := div_nonneg (target_nn _) (netRef_pos _).le

theorem ration_abs (j : ℤ) : ration j = ration j.natAbs := by
  have he : approx j = approx j.natAbs := by
    rcases show j = (j.natAbs:ℤ) ∨ j = -(j.natAbs:ℤ) by omega with h|h
    · exact congrArg approx h
    exact (congrArg approx h).trans (approx_even _)
  rw [ration,ration,targetMass,targetMass,he,netRef,netRef,Int.natAbs_natCast]

theorem ration_le (j : ℤ) : ration j ≤ 1 := by
  rw [ration_abs]
  refine (div_le_one (netRef_pos _)).mpr ?_
  rcases le_total j.natAbs 48 with h|h
  · exact netRef_med h
  exact (allot_tail h).trans (netRef_low _)

theorem ration_high {v : ℤ} (hv : v.natAbs ≤ 42) :
    1-1/2500000000 ≤ ration v := by
  rw [ration_abs]
  refine (le_div_iff₀ (netRef_pos _)).mpr ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (lower_scan hv) cushion_pos.le)
  rw [← mul_assoc]
  refine mul_le_mul (by norm_num [quality,cushion]) ?_ (netRef_pos _).le
    (by norm_num [quality,cushion])
  exact (net_ref_le _).trans (reference_le _)

end QXY.Mark
