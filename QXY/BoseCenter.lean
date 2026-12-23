module

public import QXY.BoseClocks
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! An explicit sufficient integer centre for the untruncated model. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Bose

open QXY.Ray

set_option exponentiation.threshold 16000 in
theorem fixed_stable {ν : ℕ} (hν : 2^15456 ≤ ν) : Stable denseClocks ν := by
  have hh : (2:ℝ)^15456 ≤ ν := by exact_mod_cast hν
  refine ⟨dense_ample,Nat.le_trans (by norm_num) hν,le_trans ?_ hh,?_,?_⟩
  · change (2:ℝ)^1087 ≤ 2^15456
    exact pow_le_pow_right₀ (by norm_num) (by decide)
  · rw [margin]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hh (fraction_pos denseClocks).le)
    norm_num [fraction,rangeSize,denseClocks]
  have hc := mul_nonneg denseClocks.positive.le (sq_nonneg (fraction denseClocks))
  exact le_trans (by norm_num [fraction,rangeSize,denseClocks])
    (mul_le_mul_of_nonneg_left hh hc)

end QXY.Bose
