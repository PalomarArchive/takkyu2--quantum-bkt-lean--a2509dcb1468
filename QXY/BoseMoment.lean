module

public import QXY.Seam
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Second moments are exact curvatures at every ceiling. The diagonal shift plays no role. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Bose

open Filter Topology QXY.Ray

variable {m n ν : ℕ} {s β : ℝ}

theorem deriv_seam_sum (hs : Height m ν s) (hb : 0 ≤ β) (n : ℕ) (i : Bool) (θ : ℝ) :
    HasSum (fun p => spiral m n ν s β p * phase1 i θ p) (deriv (angle m n ν β i) θ) := by
  rw [(phase1_cost i θ).summable hs hb |>.hasSum_iff]
  exact (seam_first hs hb n i θ).deriv.symm

theorem second_seam_sum (hs : Height m ν s) (hb : 0 ≤ β) (n : ℕ) (i : Bool) (θ : ℝ) :
    HasSum (fun p => spiral m n ν s β p * phase2 i θ p)
      (deriv (deriv (angle m n ν β i)) θ) := by
  rw [(phase2_cost i θ).summable hs hb |>.hasSum_iff]
  exact (seam_second hs hb n i θ).deriv.symm

def momentZ (m n ν : ℕ) (β : ℝ) (i : Bool) := -deriv (deriv (angle m n ν β i)) 0

theorem momentZ_sum (hs : Height m ν s) (hb : 0 ≤ β) (n : ℕ) (i : Bool) :
    HasSum (fun p => spiral m n ν s β p * turns i p ^ 2) (momentZ m n ν β i) := by
  refine (second_seam_sum hs hb n i 0).neg.congr_fun fun p => ?_
  simp [phase2,sq]

theorem momentZ_nn (m n ν : ℕ) (hb : 0 ≤ β) (i : Bool) : 0 ≤ momentZ m n ν β i :=
  (tsum_nonneg (fun p => mul_nonneg (spiral_nn (high_self m ν) hb p) (sq_nonneg _))).trans_eq
    (momentZ_sum (high_self m ν) hb n i).tsum_eq

theorem angle_zero (m n ν : ℕ) (hb : 0 ≤ β) (i : Bool) :
    angle m n ν β i 0 = partition m n ν β := by
  have h := seam_sum (high_self m ν) hb n i 0
  simp only [phase0,zero_mul,Real.cos_zero,mul_one] at h
  exact h.unique (spiral_sum (high_self m ν) hb n)

theorem angle_prime_zero (m n ν : ℕ) (hb : 0 ≤ β) (i : Bool) :
    deriv (angle m n ν β i) 0 = 0 := by
  rw [(seam_first (high_self m ν) hb n i 0).deriv]
  simp [phase1]

end QXY.Bose
