module

public import QXY.Model
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp

/-! Existence of the algebraic threshold in the finite-volume criterion. -/

@[expose] public section
noncomputable section

open Classical

namespace QXY

theorem threshold_ex : ∃ a, isThreshold a := by
  let f (x : ℝ) := (2*(1-x)^2-1)^2 - x*(1-x)^2
  have h : Continuous f := by unfold f; fun_prop
  obtain ⟨a,ha,he⟩ := intermediate_value_Ioo' (show (7:ℝ)/40 ≤ 9/50 by norm_num)
    h.continuousOn (show (0:ℝ) ∈ Set.Ioo (f (9/50)) (f (7/40)) by
      constructor <;> norm_num [f])
  exact ⟨a, ha.1, ha.2, sub_eq_zero.mp he⟩

end QXY
