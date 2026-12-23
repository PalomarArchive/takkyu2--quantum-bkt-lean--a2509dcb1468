module

public import QXY.TiltBound
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Reducing the uniform adjacent-level comparison to five quartic inequalities. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Polar

open Real

variable {x u v a b c w : ℝ}

def p (x : ℝ) := 1 + 3/5*x
def slope (x : ℝ) := 19/20-599/1000/p x
def deduction (x : ℝ) := 249/500 * (1-slope x^2)*x
def slack (x : ℝ) := 4/5-deduction x
def margin (x : ℝ) := 71/250*(p x-1/500)*exp (549/500-19/20*x)

def slopePoly (x : ℝ) :=
  249/500*(p x^2-(19/20*p x-599/1000)^2)*x - 4/5*p x^2

def poly (a b x : ℝ) :=
  slopePoly x + 71/250*(p x-1/500)*b*(1+19/20*(a-x))*p x^2

theorem p_ge (hx : 0 ≤ x) : 1 ≤ p x := by unfold p; linarith

theorem p_ok (hx : 0 ≤ x) : 0 < p x := zero_lt_one.trans_le (p_ge hx)

theorem paid_poly (hx : 0 ≤ x) : slopePoly x = -(slack x*p x^2) := by
  have hp := p_ok hx
  rw [slopePoly,slack,deduction,slope]
  field_simp
  ring

theorem grow_128 (hl : -128 ≤ v) (h : b ≤ (v/128+1)^128) : b ≤ exp v := by
  have ht := pow_le_pow_left₀ (show 0 ≤ v/128+1 by linarith) (add_one_le_exp _) 128
  rw [← exp_nat_mul,show ((128:ℕ):ℝ)*(v/128) = v by norm_num; ring] at ht
  exact h.trans ht

theorem certify (hx : 0 ≤ x) (hs : 0 ≤ 1+19/20*(a-x))
    (hb : b ≤ exp (549/500-19/20*a)) (hf : 0 ≤ poly a b x) :
    slack x ≤ margin x := by
  have hp := p_ge hx
  rw [poly,paid_poly hx] at hf
  have hh : 71/250*(p x-1/500)*b*(1+19/20*(a-x)) ≤ margin x := by
    rw [margin,mul_assoc _ b,show 549/500-19/20*x = (549/500-19/20*a)+19/20*(a-x) by ring,
      exp_add]
    apply mul_le_mul_of_nonneg_left _ (by linarith)
    exact mul_le_mul hb (by linarith [add_one_le_exp (19/20*(a-x))]) hs (exp_pos _).le
  apply le_of_mul_le_mul_right _ (pow_pos (p_ok hx) 2)
  linarith only [hf,mul_le_mul_of_nonneg_right hh (sq_nonneg (p x))]

end QXY.Polar
