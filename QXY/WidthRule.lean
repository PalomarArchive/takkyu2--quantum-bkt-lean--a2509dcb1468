module

public import QXY.ActiveCeiling
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Scalar certificates group all clocks of the same total and active cardinalities. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Cascade

open QXY.Mark QXY.Ray QXY.Polar

variable {I : Type} {S T A B : Finset I} {i j : I} {w f g e d : I → ℝ} {b : I → I → ℝ}
    {m l : ℕ} {x y z : ℝ}
variable {M u r p a v D R : ℝ} {q φ ψ : Finset I → ℝ} {F : Mark.Field I}
  {t : I → ℝ} {k : I}
open Real
variable {W G C P V H L U : ℝ}

variable {N J K D₀ m₀ k₀ : ℕ} {a₀ : ℝ}

def marginal (a H : ℝ) := 2 * riseRate a * H
def premium (a H u W : ℝ) := u * exp (errorBase a (H*W)) / exp (logAmp a)

structure Cell (a₀ a H u : ℝ) : Prop where
  base : 0 ≤ a₀
  order : a₀ ≤ a
  ceiling : a < 1
  pitch : 0 ≤ H
  blank : 0 < u

structure Belongs (F : Mark.Field I) (a₀ a H : ℝ) : Prop where
  center : a₀ ≤ F.c
  upper : F.c ≤ a
  mesh : F.h ≤ H

theorem amp_order (hx : 0 ≤ x) (hy : x ≤ y) (hz : y < 1) :
    exp (logAmp y) ≤ exp (logAmp x) := by
  rw [Mark.Field.exp_logAmp _ (by rwa [abs_of_nonneg (hx.trans hy)]),
    Mark.Field.exp_logAmp _ (by rw [abs_of_nonneg hx]; linarith)]
  exact Real.sqrt_le_sqrt (sub_le_sub_left (pow_le_pow_left₀ hx hy 2) _)

theorem Cell.nn (h : Cell a₀ a H u) : 0 ≤ a := h.base.trans h.order

theorem Belongs.abs (h : Belongs F a₀ a H) (hu : Cell a₀ a H u) :
    |F.c| ≤ a := by rw [abs_of_nonneg (hu.base.trans h.center)]; exact h.upper

theorem premium_rises (h : Cell a₀ a H u) (hx : 0 ≤ x) (hy : x ≤ y)
    (hz : a+H*y < 1) : premium a H u x ≤ premium a H u y := by
  have he := mul_le_mul_of_nonneg_left hy h.pitch
  have hp := mul_nonneg h.pitch hx
  have hr := price_series h.nn hp (by linarith : a+H*x < 1)
  have ht := price_series h.nn (hp.trans he) hz
  have hg : remainderPrice a (H*x) ≤ remainderPrice a (H*y) := by
    refine hasSum_le (fun k => mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp he _) (coeff_pos h.nn h.ceiling _))
      (fraction_nn _)) hr ht
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (exp_le_exp.mpr (add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp he _)
      (div_nonneg (coeff_pos h.nn h.ceiling _) (by norm_num))) hg)) h.blank.le) (exp_pos _).le

structure Rung (N m : ℕ) (a H u W V : ℝ) : Prop where
  order : W ≤ V
  short : a+H*W < 1
  check : Fits N (m+1) V (premium a H u W) (marginal a H)

inductive Ladder (N : ℕ) (a H u : ℝ) : ℕ → ℝ → Prop
  | start : Ladder N a H u 0 N
  | next {m : ℕ} {W V : ℝ} (h : Ladder N a H u m W)
      (p : Rung N m a H u W V) : Ladder N a H u (m+1) V

end QXY.Cascade
