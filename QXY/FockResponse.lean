module

public import QXY.FockTwist
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Global regularity of the log of the grand partition function and its zero-angle Hessian. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Bose

open Matrix NormedSpace Filter Topology QXY.Ray

variable {β : ℝ}

theorem angled_even (n ν : ℕ) (hb : 0 < β) (i : Bool) (θ : ℝ) :
    angled n ν β i (-θ) = angled n ν β i θ := by
  unfold angled
  refine congrArg (limUnder atTop) (funext fun m => ?_)
  refine (seam_sum (high_self m ν) hb.le n i (-θ)).unique ?_
  simpa only [phase0,neg_mul,Real.cos_neg] using seam_sum (high_self m ν) hb.le n i θ

theorem angled_periodic (n ν : ℕ) (hb : 0 < β) (i : Bool) :
    Function.Periodic (angled n ν β i) (2*Real.pi) := by
  intro θ
  unfold angled
  refine congrArg (limUnder atTop) (funext fun m => ?_)
  refine (seam_sum (high_self m ν) hb.le n i (θ+2*Real.pi)).unique ?_
  refine (seam_sum (high_self m ν) hb.le n i θ).congr_fun fun p => ?_
  have he (z : ℤ) : Real.cos ((θ + 2 * Real.pi) * z) = Real.cos (θ * z) := by
    rw [add_mul,mul_comm (2 * Real.pi),Real.cos_add_int_mul_two_pi]
  simp only [phase0,turns,he]

theorem log_full_diff (n ν : ℕ) (hb : 0 < β) (i : Bool) :
    Differentiable ℝ (fun θ => Real.log (angled n ν β i θ)) := fun θ =>
  ((angled_deriv n ν hb i θ).log (angle_full_pos n ν hb i θ).ne').differentiableAt

theorem log_full_hessian (n ν : ℕ) (hb : 0 < β) (i : Bool) :
    HasDerivAt (deriv fun θ => Real.log (angled n ν β i θ)) (-modulus n ν β i) 0 := by
  rw [modulus,neg_neg,(full_response n ν hb i).deriv]
  exact full_response n ν hb i

end QXY.Bose
