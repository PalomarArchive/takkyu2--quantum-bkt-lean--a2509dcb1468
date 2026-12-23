module

public import QXY.Cone
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Individual edge increments of the dyadic profile, for tilted estimates. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Rough

open QXY.Ray

variable {n W t u : ℕ} {i : Scale} {H E : ℝ}

theorem peak_lip (k A : ℕ) (hw : 0 < W) (h : t ≤ u+1) (h' : u ≤ t+1) :
    |peak k A W t - peak k A W u| ≤ 1/(W:ℝ) := by
  induction k generalizing A W with
  | zero => simp only [peak,sub_self,abs_zero]; positivity
  | succ k ih =>
    by_cases hm : min t u < A+W
    · nlinarith [peak_head k A hw h h' hm,sq_abs (peak (k+1) A W t - peak (k+1) A W u),
        show 0 ≤ 1/(W:ℝ) by positivity]
    rw [peak_tail _ (by omega : A+W ≤ t),peak_tail _ (by omega : A+W ≤ u)]
    exact (ih (A+W) (by omega : 0 < 2*W)).trans
      (one_div_le_one_div_of_le (by exact_mod_cast hw) (by exact_mod_cast show W ≤ 2*W by omega))

theorem cone_lip (s : Metric n i) (c : Site n) (A k : ℕ) (hw : 0 < W)
    {x y : Plane} (h : sep x y ≤ 1) :
    |cone s c A W k x - cone s c A W k y| ≤ 1/(W:ℝ) :=
  peak_lip _ _ hw (rangeTo_close s c h).1 (rangeTo_close s c h).2

theorem cone_rate {k : ℕ} (hw : 2 ≤ W) (hh : 1 ≤ H) (hk : 0 < k)
    (he : (3*(k:ℝ)+1)*(4*H^2) ≤ E * (k:ℝ)^2) :
    1/(W:ℝ) ≤ E*k/16 := by
  have hl : (2:ℝ) ≤ W := by exact_mod_cast hw
  have hp : (0:ℝ) < k := by exact_mod_cast hk
  refine le_trans (one_div_le_one_div_of_le (by norm_num) hl) ?_
  apply le_of_mul_le_mul_right _ hp
  linarith [mul_le_mul_of_nonneg_left (show 1 ≤ H^2 by nlinarith)
    (show 0 ≤ 3*(k:ℝ)+1 by positivity)]

end QXY.Rough
