module

public import QXY.CycleGap
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A radial contraction matched to the spectral gap of each cycle. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Rings

open QXY.Ray

variable {m h r N n : ℕ} {z y v a b : ℝ}

def pitch (m : ℕ) : ℝ := (622/100)/(8*(m:ℝ))
def nextRatio (m : ℕ) (z : ℝ) := (4*m*z+3)/(4*m+3*z)

structure Pace (m : ℕ) (z y : ℝ) : Prop where
  source : 0 ≤ z
  advance : z ≤ y
  below : y < 1
  slope : (y-z)*(m:ℝ) ≤ 3/4
  budget : (y-z)^2 ≤ (1-z^2)*((1-y^2)*pitch m^2)

theorem Pace.old (h : Pace m z y) : z < 1 := h.advance.trans_lt h.below

theorem Pace.cost (h : Pace m z y) (u v : ℝ) :
    (z*u+(y-z)*v)^2 ≤ u^2+(1-y^2)*pitch m^2*v^2 := by
  have hp : 0 < 1-z^2 := by nlinarith [h.source,h.old]
  apply le_of_mul_le_mul_left _ hp
  linarith only [sq_nonneg ((1-z^2)*u-z*(y-z)*v),
    mul_le_mul_of_nonneg_right h.budget (sq_nonneg v)]

theorem pitch_ok (hm : 3 ≤ m) :
    9 ≤ ((4*(m:ℝ))^2-9)*pitch m^2 := by
  have ht : (3:ℝ) ≤ m := by exact_mod_cast hm
  have hp : (0:ℝ) < m := by linarith
  unfold pitch
  field_simp
  nlinarith

theorem pace_next (hm : 3 ≤ m) (hz : 0 ≤ z) (hv : z < 1) :
    Pace m z (nextRatio m z) := by
  have ht : (3:ℝ) ≤ m := by exact_mod_cast hm
  have hp : 0 < 4*(m:ℝ)+3*z := by linarith
  have hd : nextRatio m z-z = 3*(1-z^2)/(4*m+3*z) := by unfold nextRatio; field_simp; ring
  have he : 1-nextRatio m z^2 = ((4*(m:ℝ))^2-9)*(1-z^2)/(4*m+3*z)^2 := by
    unfold nextRatio
    field_simp
    ring
  refine ⟨hz,?_,?_,?_,?_⟩
  · rw [← sub_nonneg,hd]
    exact div_nonneg (by nlinarith) hp.le
  · rw [nextRatio,div_lt_one hp]
    nlinarith
  · rw [hd,div_mul_eq_mul_div,div_le_iff₀ hp]
    nlinarith [mul_nonneg (sq_nonneg z) (show 0 ≤ (m:ℝ) by linarith)]
  rw [hd,he,div_pow,div_mul_eq_mul_div,← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  linarith only [mul_le_mul_of_nonneg_right (pitch_ok hm) (sq_nonneg (1-z^2))]

def reserve (z : ℝ) := ((1-z)/(1+z))^2

theorem reserve_step (hm : 3 ≤ m) (hz : 0 ≤ z) :
    reserve (nextRatio m z)*(2*m+1:ℝ)^3 ≤ reserve z*(2*(m:ℝ)-1)^3 := by
  have ht : (3:ℝ) ≤ m := by exact_mod_cast hm
  have hp : 0 < 4*(m:ℝ)+3*z := by linarith
  have hn : 0 < 1+nextRatio m z := by unfold nextRatio; positivity
  have he : (1-nextRatio m z)/(1+nextRatio m z) =
      (1-z)/(1+z)*((4*m-3)/(4*m+3)) := by
    rw [div_eq_iff hn.ne']
    unfold nextRatio
    field_simp
    ring
  rw [reserve,he,mul_pow,mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  rw [div_pow,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  nlinarith [show 9 ≤ (m:ℝ)^2 by nlinarith]

theorem reserve_ratio {d : ℝ} (hz : 0 ≤ z) (hd : 1 ≤ d)
    (h : reserve z ≤ reserve d) : 1 ≤ d*z := by
  have he : (1-z)/(1+z) ≤ (d-1)/(1+d) := by
    apply le_of_sq_le_sq _ (div_nonneg (by linarith) (by linarith))
    rw [show (d-1)/(1+d) = -((1-d)/(1+d)) by ring,neg_sq]
    exact h
  rw [div_le_div_iff₀ (by linarith) (by linarith)] at he
  linarith

end QXY.Rings
