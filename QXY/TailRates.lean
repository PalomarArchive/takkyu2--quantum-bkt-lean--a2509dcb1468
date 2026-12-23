module

public import QXY.Multiscale
public import QXY.Target
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Rates for a growing sequence of dyadic radius ratios. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Cluster

open QXY.Ray QXY.Rough

open QXY.Rings
variable {a u : ℝ}
def regularRate (s r : ℝ) := 1/(65536*s^4*r^2)
def largeRate (s r : ℝ) := 1/(67108864*s^6*r^2)
def areaRate (s r : ℝ) := 25*s^2*r^2

variable {s t r R v : ℝ}

theorem normal_rate (hs : 0 < s) (hr : 0 < r) (hv : v ≤ areaRate s r) (hn : 0 ≤ v)
    (ht : t = 1/(128*s^2)) (ha : 0 ≤ a) (_hu : 0 ≤ u)
    (ha' : a ≤ regularRate s r) (hu' : u ≤ largeRate s r)
    (hp : 0 < R) (hR : R^2 ≤ 2*s^2*r^2) :
    t*a + v/2*a^2 + u ≤ regularRate (2*s) R := by
  subst t
  have hnn : 0 ≤ areaRate s r := hn.trans hv
  refine le_trans (b:=1/(128*s^2)*regularRate s r + areaRate s r/2*regularRate s r^2 +
    largeRate s r) (by gcongr) ?_
  refine le_trans (b:=1/(65536*(2*s)^4*(2*s^2*r^2))) ?_
    (one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left hR (by positivity)))
  unfold areaRate regularRate largeRate
  field_simp
  norm_num

theorem large_rate (hs : 0 < s) (hr : 0 < r) (hv : v ≤ areaRate s r) (hn : 0 ≤ v)
    (ha : 0 ≤ a) (hu : 0 ≤ u)
    (ha' : a ≤ regularRate s r) (hu' : u ≤ largeRate s r)
    (hp : 0 < R) (hR : R^2 ≤ 2*s^2*r^2) :
    v^2/2*a^3 + v*a*u ≤ largeRate (2*s) R := by
  have hnn : 0 ≤ areaRate s r := hn.trans hv
  have hrn : 0 ≤ regularRate s r := ha.trans ha'
  refine le_trans (b:=areaRate s r^2/2*regularRate s r^3 +
    areaRate s r*regularRate s r*largeRate s r) (by gcongr) ?_
  refine le_trans (b:=1/(67108864*(2*s)^6*(2*s^2*r^2))) ?_
    (one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left hR (by positivity)))
  unfold areaRate regularRate largeRate
  field_simp
  norm_num

theorem small_finish (hs : 4096 ≤ s) (hr : 0 < r) (hv : v ≤ areaRate s r)
    (ha : 0 ≤ a) (hu : 0 ≤ u)
    (ha' : a ≤ regularRate s r) (hu' : u ≤ largeRate s r) :
    v*(a+u) ≤ 1/2 := by
  have hh : 0 < s := by linarith
  refine le_trans (b:=areaRate s r*(regularRate s r+largeRate s r))
    (mul_le_mul hv (add_le_add ha' hu') (by positivity) (by unfold areaRate; positivity)) ?_
  unfold areaRate regularRate largeRate
  field_simp
  obtain ⟨x,hx,h⟩ := exists_nonneg_add_of_le hs
  rw [← h]
  apply sub_nonneg.mp
  ring_nf
  positivity

end QXY.Cluster
