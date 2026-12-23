module

public import QXY.Boost
public import QXY.Equator
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The quadratic confinement left after an exponential tilt in the site magnetizations. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Rough

open QXY.Ray

variable {C u v x y : ℝ}

theorem cost_boost (hu : u^2 = 1-x^2) :
    (u*Real.exp (x^2/4))^2 ≤ 1-x^2/2 := by
  have hx : 0 ≤ 1-x^2/2 := by nlinarith [sq_nonneg u]
  rw [mul_pow,hu,sq (Real.exp _),← Real.exp_add,← le_div_iff₀ (Real.exp_pos _),
    div_eq_mul_inv,← Real.exp_neg]
  have h := Real.add_one_le_exp (-(x^2/4+x^2/4))
  nlinarith only [mul_le_mul_of_nonneg_left h hx,sq_nonneg (x^2)]

theorem two_costs (hx : u^2=1-x^2) (hy : v^2=1-y^2) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    u*v*Real.cosh ((x-y)/2) ≤ 1-(x^2+y^2)/4 := by
  have he := (Real.cosh_le_exp_half_sq ((x-y)/2)).trans
    (Real.exp_le_exp.mpr (show ((x-y)/2)^2 / 2 ≤ x^2/4+y^2/4 by nlinarith [sq_nonneg (x+y)]))
  rw [Real.exp_add] at he
  refine (mul_le_mul_of_nonneg_left he (mul_nonneg hu hv)).trans ?_
  nlinarith only [cost_boost hx,cost_boost hy,
    sq_nonneg (u*Real.exp (x^2/4)-v*Real.exp (y^2/4))]

theorem scaled_cost (hc : 0 < C) (hx : u^2=C^2-x^2) (hy : v^2=C^2-y^2)
    (hu : 0 ≤ u) (hv : 0 ≤ v) :
    u*v*Real.cosh ((x-y)/(2*C)) ≤ C^2-(x^2+y^2)/4 := by
  have he := two_costs (u:=u/C) (v:=v/C) (x:=x/C) (y:=y/C)
    (by rw [div_pow,hx,div_pow]; field_simp)
    (by rw [div_pow,hy,div_pow]; field_simp)
    (div_nonneg hu hc.le) (div_nonneg hv hc.le)
  rw [← sub_div,div_div,mul_comm C] at he
  field_simp at he
  rw [mul_comm C 2] at he
  linarith only [he]

end QXY.Rough
