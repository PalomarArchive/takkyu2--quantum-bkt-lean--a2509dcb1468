module

public import QXY.Warm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! An unconditional winding test for a product of rate-three approximants with arbitrary shifts and holes. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Rough

open QXY.Ray

def tolerance : ℝ := 1/20000000

theorem cofinal_goal (N : ℕ) : ∃ n ≥ N, Even (side n) ∧ Goal (PrismClass n) payoff tolerance := by
  obtain ⟨n,hn,he,hc⟩ := seed0_ok N
  exact ⟨n,hn,he,start_law (z:=opening) (by norm_num [seed0]) (by norm_num [seed0])
    (by norm_num [seed0]) prism_initial
    (by norm_num [tolerance]) (by norm_num [tolerance,opening]) hc⟩

end QXY.Rough
