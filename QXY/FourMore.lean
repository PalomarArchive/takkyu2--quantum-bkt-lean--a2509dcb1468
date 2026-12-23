module

public import QXY.FullTrace
public import QXY.Moments
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A single higher-rate partition function dominates both angular derivatives, uniformly in the ceiling. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Bose

open Matrix NormedSpace Filter Topology QXY.Mark

variable {m n ν : ℕ} {s β : ℝ}

def cover (p : Page n) := (4:ℝ)^(hops p).length

def major (m n ν : ℕ) (β : ℝ) :=
  (exp (box ν (fun _ : Site n => β) (traffic m (fun _ => β*4)))).trace

theorem major_sum (hs : Height m ν s) (hb : 0 ≤ β) (n : ℕ) :
    HasSum (fun p => spiral m n ν s β p * cover p) (major m n ν β) := by
  simpa only [major,cover,factor_const] using
    spiral_tilt hs hb (show ∀ _ : Arc n, (0:ℝ) ≤ 4 from fun _ => by norm_num)

theorem major_mono (n ν : ℕ) (hb : 0 ≤ β) : Monotone (fun m => major m n ν β) := by
  intro m k h
  have hs := high_self k ν
  exact hasSum_le (fun p => mul_le_mul_of_nonneg_right (spiral_le h hs hb p)
    (by unfold cover; positivity)) (major_sum (hs.drop h) hb n) (major_sum hs hb n)

theorem major_bound (h : ν ≤ m+1) (hb : 0 < β) (n : ℕ) :
    major m n ν β ≤ Real.exp (bill ν β (fun _ : Arc n => 3*β) 0) * upperZ n ν β := by
  have he := traffic_bill h hb (show ∀ _ : Arc n, 0 ≤ 3*β from fun _ => by positivity)
    (fun _ => by linarith)
  rw [reduce_box,symm_fixed (traffic_const ..),show β+3*β = β*4 by ring] at he
  exact he.trans (mul_le_mul_of_nonneg_left (partition_ub h hb _) (Real.exp_pos _).le)

theorem major_limit (n ν : ℕ) (hb : 0 < β) :
    Tendsto (fun m => major m n ν β) atTop
      (𝓝 (limUnder atTop (fun m => major m n ν β))) := by
  refine fixed_limit (major_mono n ν hb.le) (C := Real.exp
    (bill ν β (fun _ : Arc n => 3*β) 0) * upperZ n ν β) ?_
  filter_upwards [eventually_ge_atTop ν] with m hm
  exact major_bound (by omega) hb n

end QXY.Bose
