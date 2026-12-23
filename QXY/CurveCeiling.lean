module

public import QXY.TurnBalance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Complete a scalar square to remove the dependence on the sign imbalance. -/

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


def ceilingCharge (a H W P : ℝ) :=
  riseRate a*W*H + (3*curvature a*W^2-P^2)/4 * H^2 + (riseRate a)^2/3

theorem curved_one {c : ℝ} (hc : |c| < 1) : 1 ≤ curvature c := by
  have hu := curved_mono (le_refl 0) (abs_nonneg c) hc
  rw [curved_abs hc]
  exact le_trans (by norm_num [curvature,termCoeff]) hu

theorem charge_comparison (hp : 0 ≤ P) (hw : P ≤ W)
    (hu : 1 ≤ U) (hd : U ≤ D) (hL : 0 ≤ L) (hh : 0 ≤ x) (hx : x ≤ H)
    (v : ℝ) :
    L*(2*x*(W/2+v)) - U*((P^2/4 - 3*(W^2/4-v^2))*x^2) ≤
      L*W*H + (3*D*W^2-P^2)/4*H^2 + L^2/3 := by
  have h₁ : 0 ≤ 3*D*W^2-P^2 := by
    linarith only [mul_le_mul_of_nonneg_right (hu.trans hd) (sq_nonneg W),
      pow_le_pow_left₀ hp hw 2,sq_nonneg W]
  linarith only [sq_nonneg (L-3*x*v),mul_le_mul_of_nonneg_right hu (sq_nonneg (x*v)),
    mul_le_mul_of_nonneg_right hx (mul_nonneg hL (hp.trans hw)),
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hh hx 2) h₁,
    mul_le_mul_of_nonneg_right hd (sq_nonneg (x*W)),
    mul_le_mul_of_nonneg_right hu (sq_nonneg (x*P))]

theorem Window.ceiling (h : Window T d w f b) (hc : Chronology F S t e)
    (hi : i ∈ S) (h₀ : i ∉ T) (ht : T ⊆ S)
    (hw : ∑ j ∈ T, w j ≤ W) (hH : F.h ≤ H)
    (h₁ : 0 ≤ F.c) (h₂ : |F.c| ≤ a) (ha : a < 1) :
    -riseRate F.c * linearPart F i T f -
      curvature F.c/2 * secondPart F i T f b ≤ ceilingCharge a H W (∑ j ∈ T, d j) := by
  obtain ⟨v,hv,hl,hu⟩ := h.envelope (leftOf F i) (unlike e i) hw
  have hx := h₂.trans_lt ha
  have hh := curved_one hx
  have hr : 0 ≤ riseRate F.c := coeff_pos h₁ ((le_abs_self _).trans_lt hx) _
  have hr' := (le_abs_self _).trans (rise_abs h₂ ha)
  have hp := h.turn_lower hc hi h₀ ht
  have hP : 0 ≤ ∑ j ∈ T, d j := sum_nonneg h.nn
  have he : ∑ j ∈ T, d j ≤ W :=
    (sum_le_sum fun j hj => (h.single _ hj).1.trans (h.single _ hj).2).trans hw
  have h₃ := mul_le_mul_of_nonneg_left hl (show 0 ≤ 2*F.h by linarith [F.nn])
  rw [← line_gain hc hi h₀ ht] at h₃
  refine le_trans ?_ (charge_comparison hP he hh (curv_range h₂ ha).2
    (hr.trans hr') F.nn hH v)
  have h₄ : 0 ≤ 2*F.h*(W/2+v) := by
    have := hP.trans he
    have := F.nn
    positivity
  linarith only [mul_le_mul_of_nonneg_left h₃ hr,mul_le_mul_of_nonneg_right hr' h₄,
    mul_le_mul_of_nonneg_left hp (zero_le_one.trans hh),
    mul_le_mul_of_nonneg_right hu (mul_nonneg (zero_le_one.trans hh) (sq_nonneg F.h))]

end QXY.Cascade
