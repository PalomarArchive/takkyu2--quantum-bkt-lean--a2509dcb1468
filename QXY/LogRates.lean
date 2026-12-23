module

public import QXY.CubicCost
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Rational upper bounds on each term, monotone in the size of the midpoint field. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Polar

open QXY.Mark QXY.Ray
variable {I : Type} {S T A B : Finset I} {i j k : I} {F : Mark.Field I}
variable {a b c x y z R D W : ℝ} {f g w : Finset I → ℝ}


theorem rate_eq (hc : |c| < 1) : riseRate c = c/(1-c^2) := by
  obtain ⟨h,h'⟩ := abs_lt.mp hc
  have h₁ : 0 < 1+c := by linarith
  have h₂ : 0 < 1-c := by linarith
  rw [riseRate,termCoeff,pow_one,pow_one,show 1-c^2=(1+c)*(1-c) by ring]
  field_simp
  ring

theorem curved_eq (hc : |c| < 1) : curvature c = (1+c^2)/(1-c^2)^2 := by
  obtain ⟨h,h'⟩ := abs_lt.mp hc
  have h₁ : 0 < 1+c := by linarith
  have h₂ : 0 < 1-c := by linarith
  rw [curvature,termCoeff,show 1+1=(2:ℕ) by rfl,div_pow,div_pow,show 1-c^2=(1+c)*(1-c) by ring]
  field_simp
  ring

theorem curved_abs (hc : |c| < 1) : curvature c = curvature |c| := by
  rw [curved_eq hc,curved_eq (by rwa [abs_abs]),sq_abs]

theorem rate_mono (hc : 0 ≤ c) (ha : c ≤ a) (hu : a < 1) : riseRate c ≤ riseRate a := by
  have hp := hc.trans ha
  have hq : 0 < 1-a^2 := by nlinarith
  rw [rate_eq (by rw [abs_of_nonneg hc]; linarith),rate_eq (by rw [abs_of_nonneg hp]; linarith)]
  gcongr

theorem curved_mono (hc : 0 ≤ c) (ha : c ≤ a) (hu : a < 1) : curvature c ≤ curvature a := by
  have hp := hc.trans ha
  have hq : 0 < 1-a^2 := by nlinarith
  rw [curved_eq (by rw [abs_of_nonneg hc]; linarith),curved_eq (by rw [abs_of_nonneg hp]; linarith)]
  gcongr

theorem excess_eq (ha : 0 ≤ a) (hr : 0 ≤ R) (h : a+R < 1) :
    excessSlope a R = R^2*(3*a+a^3+R*(1+a^2))/((1-(a+R)^2)*(1-a^2)^2) := by
  have ht : |a| < 1 := by rw [abs_of_nonneg ha]; linarith
  have hp : 0 < 1-(a+R)^2 := by nlinarith
  have hq : 0 < 1-a^2 := by nlinarith
  rw [excessSlope,rate_eq (by rwa [abs_of_nonneg (add_nonneg ha hr)]),
    rate_eq ht,curved_eq ht]
  field_simp
  ring

theorem excess_mono (hc : 0 ≤ c) (ha : c ≤ a) (hr : 0 ≤ R) (h : a+R < 1) :
    excessSlope c R ≤ excessSlope a R := by
  have hl := hc.trans ha
  have hp : 0 < 1-(a+R)^2 := by nlinarith
  have hq : 0 < 1-a^2 := by nlinarith
  rw [excess_eq hc hr (by linarith),excess_eq hl hr h]
  gcongr
  nlinarith

end QXY.Polar
