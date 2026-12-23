module

public import QXY.ArcCost
public import QXY.FreeTrace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Finite box bounds on the full trace and the equal-time numerator, independent of the local ceiling. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Bose

open Matrix NormedSpace

variable {m n ν : ℕ} {β : ℝ}

def upperZ (n ν : ℕ) (β : ℝ) :=
  Real.exp ((Fintype.card (Arc n):ℝ)*β*(16*scale ν β)) *
    wall ν β ^ Fintype.card (Site n)

theorem upperZ_pos (n ν : ℕ) (hb : 0 < β) : 0 < upperZ n ν β :=
  mul_pos (Real.exp_pos _) (pow_pos (wall_pos ν hb) _)

theorem partition_ub (h : ν ≤ m+1) (hb : 0 < β) (n : ℕ) :
    partition m n ν β ≤ upperZ n ν β := by
  refine (free_upper h hb n).trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le)
  rw [free_trace]
  exact pow_le_pow_left₀ (scalarZ_pos ..).le (scalarZ_bound m ν hb) _

theorem partition_lb (h : ν ≤ m+1) (hb : 0 ≤ β) (n : ℕ) :
    1 ≤ partition m n ν β := by
  have hs := pin_metz m ν (fun _ : Site n => β) univ
  refine le_trans (b := (exp (pinning m ν (fun _ : Site n => β) univ)).trace)
    ?_ (metz_mono (B := bath m n ν β) hs (bath_metz _ _ _ hb) (pin_symm ..) (bath_symm ..) ?_)
  · rw [free_trace]
    exact one_le_pow₀ (scalarZ_floor h β)
  rw [bath_eq,box,add_sub_cancel_left]
  exact traffic_pos m fun _ => hb

theorem num_nn (m ν : ℕ) (hb : 0 ≤ β) (x : Site n) :
    0 ≤ numerator m ν β x :=
  ((bath_metz m n ν hb).heat.mul (move_nn m 0 x)).trace

theorem num_le (h : ν ≤ m+1) (hb : 0 < β) (x : Site n) :
    numerator m ν β x ≤ 16*scale ν β * partition m n ν β := by
  apply (div_le_iff₀ (partition_pos m n ν hb.le)).mp
  change avg (bath m n ν β) (move m 0 x) ≤ _
  rw [bath_eq]
  exact (bath_confined h hb n).off ..

end QXY.Bose
