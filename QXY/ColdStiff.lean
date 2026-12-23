module

public import QXY.JoinedSlab
public import QXY.SlabRegular
public import QXY.GrandResponse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Uniform positivity of the full thermal logarithmic curvature on the unbounded cold ray. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Bose

open QXY.Ray QXY.Dipole Filter Topology

variable {p : Settings} {m n ν : ℕ} {β : ℝ}

def coldU := reward 8 / 6

theorem coldU_pos : 0 < coldU := div_pos (reward_pos _) (by norm_num)

theorem dense_modulus (h : Stable p ν) (hm : 2*ν ≤ m) (hb : 1 ≤ β) (n : ℕ) (i : Bool) :
    coldU ≤ stiffness m n ν β i := by
  have he := (all_wind h hm (slab_regular h hb hm n i) i).trans
    (mul_le_mul_of_nonneg_left (winding_le_moment h.time_pos.le (short_enough h hb) m n ν i)
      (by norm_num))
  rw [close_part,sub_add_cancel] at he
  rw [stiffness,le_div_iff₀ (partition_pos _ _ _ (by linarith)),coldU]
  linarith only [he]

theorem cold_modulus (h : Stable p ν) (hb : 1 ≤ β) (n : ℕ) (i : Bool) :
    coldU ≤ modulus n ν β i := by
  apply ge_of_tendsto (modulus_limit n ν (by linarith : 0 < β) i)
  filter_upwards [eventually_ge_atTop (2*ν)] with m hm
  exact dense_modulus h hm hb n i

end QXY.Bose
