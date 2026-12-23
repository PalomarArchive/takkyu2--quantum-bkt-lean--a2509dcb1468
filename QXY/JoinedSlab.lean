module

public import QXY.SlabTurns
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Sum over the split of a positive Bose word, including the common diagonal shift. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Bose

open QXY.Ray Matrix

variable {m n ν : ℕ} {a c : ℝ}

def loopTest (m ν : ℕ) (β : ℝ) (i : Bool) (v : List (Glyph n)) :=
  Real.exp (-(β * shift n (room m ν))) *
    (run m ν (room m ν) (standard n) v).trace * bit (wind i (arcs v) ≠ 0)

theorem pair_split (z : Page n × Page n) (m ν : ℕ) (a c : ℝ) (i : Bool) :
    splitTime c a z * loopTest m ν (c+a) i (stitch z) =
      ∑ σ : State m n, ∑ τ, byPair ν a c σ τ i z := by
  have he : run m ν (room m ν) (standard n) (stitch z) =
      run m ν (room m ν) (standard n) (script z.1) *
      run m ν (room m ν) (standard n) (script z.2) := by
    simp only [stitch,run,decodeTape,script,List.map_append,List.prod_append]
  rw [loopTest,he,add_mul,neg_add,Real.exp_add,sum_comm]
  simp only [trace,diag_apply,Matrix.mul_apply,splitTime,sum_mul,mul_sum,byPair,sheet,ticket,
    prefactor,reaches]
  refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
  ring

theorem joined_wind (ha : 0 ≤ a) (hc : 0 ≤ c) (m n ν : ℕ) (i : Bool) :
    HasSum (fun v : List (Glyph n) => poisson (c+a) v.length * loopTest m ν (c+a) i v)
      (windingMass m n ν a hc i) := by
  refine shift_series ?_ ((stitch_push c a (Glyph n)).test (loopTest m ν (c+a) i))
  rw [turn_pairs ha hc]
  simp only [pair_split]
  exact hasSum_sum (s:=univ) fun σ _ => hasSum_sum (s:=univ) fun τ _ =>
    (byPair_weight ha hc ν σ τ i).sum.hasSum

theorem winding_le_moment (ha : 0 ≤ a) (hc : 0 ≤ c) (m n ν : ℕ) (i : Bool) :
    windingMass m n ν a hc i ≤ momentZ m n ν (c+a) i := by
  have hl := (List.equivSigmaTuple.symm.hasSum_iff).mpr (joined_wind ha hc m n ν i)
  have hs := high_self m ν
  have hb := add_nonneg hc ha
  refine hasSum_le (fun p => ?_) hl (momentZ_sum hs hb n i)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (indicator_le (wind i (hops p)))
    (spiral_nn hs hb p))
  change poisson (c+a) (script p).length * loopTest m ν (c+a) i (script p) ≤ _
  simp only [loopTest,spiral,contribution,mul_one,prefactor,hops,script,List.length_ofFn]
  exact le_of_eq (by ring)

end QXY.Bose
