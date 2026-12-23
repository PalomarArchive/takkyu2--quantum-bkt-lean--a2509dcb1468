module

public import QXY.StoppingLine
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Order averaging with three units for each marked clock and one for each waiting clock. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Polar

def threeRoll : RollPlan 266 where
  valid b j := 3*j+b ≤ 372
  credit b := claw (266-b)
  play b := claw (266-(b+1))
  beginCost _ _ := voucher_le (zero_le_one.trans ratio_50) ..
  stage _ _ _ _ := le_rfl
  paid _ _ _ _ he := False.elim (he rfl)
  future b hb j hj := by
    rw [show 266-(b+1) = 266-b-1 by omega]
    exact voucher_step (by decide) ratio_50 (by omega)
  fall _ _ j _ := claw_anti _ (Nat.sub_le j 1)
  stop b hb j hj h := by
    have hh : claw (266-(b+1)) (j-1) = 0 := claw_stop (by omega) (by omega) (by omega)
    refine ⟨claw_stop (by omega) (by omega) (by omega),?_,Or.inr hh⟩
    exact le_antisymm ((claw_anti _ (Nat.sub_le _ 1)).trans hh.le) (claw_nn ..)

def factor := claw 266

theorem factor_bound : EndsAt 122 factor :=
  fun _ => ⟨claw_nn .., fun h => claw_lim (by decide) le_rfl h⟩

theorem factor_top (j : ℕ) : factor j ≤ 1 := voucher_le (zero_le_one.trans ratio_50) ..

def threePlan : HarvestPlan 266 122 870 where
  roll := threeRoll
  upper _ := factor
  allowance k := k - (122:ℝ)
  base _ := le_rfl
  final _ _ _ _ := le_rfl
  step _ _ _ j hj :=
    mul_le_mul_of_nonneg_right (sub_le_sub_left (by exact_mod_cast hj) _) (factor_bound j).1
  bound _ _ _ := factor_bound
  pos _ h _ := sub_pos.mpr (by exact_mod_cast lt_trans (by decide : 122 < 266) h)
  fit := by decide
  valid j := (factor_bound j).2

theorem threeBand : Band (19/100) (1/1400) (1/2) 122 266 870 := by
  constructor <;> norm_num [coversStep]

end QXY.Polar
