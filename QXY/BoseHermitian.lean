module

public import QXY.BlockHeat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Reality and positivity in each fixed-number sector, including the vacuum. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Bose

open Matrix NormedSpace
open scoped ComplexConjugate

variable {n m k ν : ℕ} {β : ℝ}

theorem threaded_self (m n ν : ℕ) (i : Bool) (θ : ℝ) :
    (threaded m n ν i θ).IsHermitian := by
  let f (a : Arc n) := phase θ (cross i a) • (move m (dst a) (src a)).map Complex.ofReal
  have h (a : Arc n) : (f a)ᴴ = f (rev a) := by
    unfold f
    rw [conjTranspose_smul,real_conjTranspose,move_t,cross_rev,phase_neg,Complex.star_def,
      src_rev,dst_rev]
  change IsHermitian ((∑ x : Site n, well m ν x).map Complex.ofReal - ∑ a, f a)
  rw [Matrix.IsHermitian,conjTranspose_sub,conjTranspose_sum,real_conjTranspose,transpose_sum]
  simp only [well_t,h,sum_rev]

theorem sector_self (n k ν : ℕ) (i : Bool) (θ : ℝ) :
    (sectorTwist n k ν i θ).IsHermitian :=
  (threaded_self k n ν i θ).submatrix _

def sectorAngle (n k ν : ℕ) (β : ℝ) (i : Bool) (θ : ℝ) :=
  (exp ((-(β:ℂ)) • sectorTwist n k ν i θ)).trace

theorem sector_angle_pos (n k ν : ℕ) (β : ℝ) (i : Bool) (θ : ℝ) :
    0 < (sectorAngle n k ν β i θ).re ∧ (sectorAngle n k ν β i θ).im = 0 := by
  let _ := sector_nonempty n k
  exact exp_hermitian_strict ((sector_self n k ν i θ).smul (by simp [IsSelfAdjoint]))

end QXY.Bose
