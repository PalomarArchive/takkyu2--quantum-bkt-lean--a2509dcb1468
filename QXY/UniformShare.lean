module

public import QXY.Bending
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The narrow Gaussian component occupies only a small fraction at every real point. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Pulse

open QXY.Rough
namespace Sheet
variable (L : Sheet) (H : L.Correct) {b p : ℝ}
include H

theorem share_small (hf : Live L.strong) (hg : Live L.weak)
    (hc : L.slim-L.wide ≤ 1/4) (hp : 0 < L.peak)
    {x : ℝ} (hx : 0 ≤ x) (hx' : x < 36) :
    Share L.strong L.weak L.wide L.slim (5/4*(L.peak/10000)) x := by
  let j := ⌊x⌋₊
  have hj : (j:ℝ) ≤ x := Nat.floor_le hx
  have hk : x < j+1 := Nat.lt_floor_add_one _
  have h₁ : j < 36 := by exact_mod_cast hj.trans_lt hx'
  have hp' : 0 < (L.peak:ℝ)/10000 := by positivity
  have ha := L.share_nat H (by omega : j ≤ 36)
  have hb := L.share_nat H (by omega : j+1 ≤ 36)
  rw [Nat.cast_add_one] at hb
  by_cases hu : x ≤ j+1/2
  · have hh := between hf hg hp' (L.bend H (by omega : j ≤ 36)) hc
      (by norm_num) (sub_nonneg.mpr hj) (by linarith) ha hb
    simpa using hh
  have hh := L.bend H (by omega : j+1 ≤ 36)
  rw [Nat.cast_add_one] at hh
  have hv := between (u := -1) hf hg hp' (by rw [← sub_eq_add_neg,sub_neg_eq_add,mul_comm]; exact hh) hc
    (by norm_num) (sub_nonneg.mpr hk.le) (by linarith) hb (by simpa using ha)
  rwa [show ↑j+1+(↑j+1-x)*(-1:ℝ) = x by ring] at hv

theorem uniform_share (hf : Live L.strong) (hg : Live L.weak) (h : Limited L.weak b)
    (hc : L.slim-L.wide ≤ 1/4) (hd : 0 ≤ L.slim-L.wide) (hb : b ≤ 2*(L.slim-L.wide)*36)
    (hp : 0 < L.peak) (x : ℝ) :
    Share L.strong L.weak L.wide L.slim (5/4*(L.peak/10000)) x := by
  suffices hh : ∀ y, 0 ≤ y → Share L.strong L.weak L.wide L.slim (5/4*(L.peak/10000)) y by
    rcases le_total 0 x with h₁|h₁
    · exact hh x h₁
    simpa only [Share,bellSum_even] using hh (-x) (neg_nonneg.mpr h₁)
  intro y hy
  rcases lt_or_ge y 36 with h₁|h₁
  · exact L.share_small H hf hg hc hp hy h₁
  have ha := L.share_nat H (by decide : 36 ≤ 36)
  norm_num only [Nat.cast_ofNat] at ha
  refine far_share hf hg (by positivity) h ?_ hd hb (by norm_num) h₁
  exact ha.trans (mul_le_mul_of_nonneg_right (by linarith [Nat.cast_nonneg (α:=ℝ) L.peak])
    (bellSum_nn ..))

end Sheet

end QXY.Pulse
