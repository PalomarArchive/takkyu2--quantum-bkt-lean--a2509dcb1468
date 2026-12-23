module

public import QXY.Moments
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! Existence of the actual derivatives used in the helicity modulus. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY

variable {J β : ℝ}

theorem logTwist_diff (h : 0 ≤ β * J) (m n : ℕ) (i : Bool) :
    Differentiable ℝ (fun θ => Real.log (twistedZ m n J β i θ)) :=
  fun θ => ((deriv_Z h m n i θ).log (twistedZ_pos ..).ne').differentiableAt

theorem logTwist_stationary (h : 0 ≤ β * J) (m n : ℕ) (i : Bool) :
    HasDerivAt (fun θ => Real.log (twistedZ m n J β i θ)) 0 0 := by
  have hd := (deriv_Z h m n i 0).log (twistedZ_pos ..).ne'
  rwa [speed_zero,zero_div] at hd

theorem logTwist_curvature (h : 0 ≤ β * J) (m n : ℕ) (i : Bool) :
    HasDerivAt (deriv fun θ => Real.log (twistedZ m n J β i θ)) (-U m n J β i) 0 := by
  rw [U,neg_neg]
  apply DifferentiableAt.hasDerivAt
  have he : deriv (fun θ => Real.log (twistedZ m n J β i θ)) =
      speed m n (β * J) i / twistedZ m n J β i :=
    funext fun θ => ((deriv_Z h m n i θ).log (twistedZ_pos ..).ne').deriv
  rw [he]
  exact ((deriv_speed h m n i).div (deriv_Z h m n i 0)
    (twistedZ_pos ..).ne').differentiableAt

end QXY
