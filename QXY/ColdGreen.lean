module

public import QXY.SlabRegular
public import QXY.FullTrace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Lower bound for the full Bose–Hubbard two-point function, uniform in the period and cold temperature. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Bose

open QXY.Ray QXY.Dipole Filter Topology

variable {p : Settings} {m n ν : ℕ} {β : ℝ}

def coldG (ν : ℕ) := (ν:ℝ) * reward 192 / 16
def coldExponent := 384 * softness

theorem coldG_pos (h : Stable p ν) : 0 < coldG ν :=
  div_pos (mul_pos h.pos (reward_pos _)) (by norm_num)
theorem coldExponent_pos : 0 < coldExponent := mul_pos (by norm_num) soft_pos

theorem dense_pair (h : Stable p ν) (hm : 2*ν ≤ m) (hb : 1 ≤ β) (x : Site n) :
    coldG ν * (1+(R x:ℝ)) ^ (-coldExponent) ≤ equalTime m ν β x := by
  have he := all_pair h hm (slab_regular h hb hm n false) x
  rw [close_part,close_pair,sub_add_cancel,reward_path] at he
  have hv := h.pos
  have hp := partition_pos m n ν (by linarith : 0 ≤ β)
  rw [equalTime,le_div_iff₀ hp,coldG,coldExponent]
  have ht := mul_le_mul_of_nonneg_left he hv.le
  rw [show (ν:ℝ) * (8 * (2 * ((ν:ℝ)⁻¹ * numerator m ν β x))) =
    16 * numerator m ν β x by field_simp; ring] at ht
  linarith only [ht]

theorem cold_green (h : Stable p ν) (hb : 1 ≤ β) (x : Site n) :
    coldG ν * (1+(R x:ℝ)) ^ (-coldExponent) ≤ green ν β x := by
  apply ge_of_tendsto (green_limit ν (by linarith : 0 < β) x)
  filter_upwards [eventually_ge_atTop (2*ν)] with m hm
  exact dense_pair h hm hb x

end QXY.Bose
