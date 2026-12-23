module

public import QXY.ActiveMaximum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Opposite-sign mass as a centered linear statistic of the active weights. -/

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


def signed (S : Finset I) (e w : I → ℝ) := ∑ j ∈ S, w j * e j

theorem signed_cap (hs : Signs e S) (hw : ∀ j, 1 ≤ w j) :
    |signed S e w| ≤ ∑ j ∈ S, w j := by
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun j hj => ?_)
  rw [abs_mul,abs_of_nonneg (zero_le_one.trans (hw j))]
  rcases hs.all j hj with h|h <;> rw [h] <;> simp

theorem opp_eq (hs : Signs e S) (hi : i ∈ S) (w : I → ℝ) :
    ∑ j ∈ opposite S e i, w j = (∑ j ∈ S, w j)/2 - e i*signed S e w/2 := by
  rw [opposite,sum_filter,signed,mul_sum,sum_div,sum_div,← sum_sub_distrib]
  refine sum_congr rfl fun j hj => ?_
  rcases hs.all i hi with h|h <;> rcases hs.all j hj with h'|h' <;> rw [h,h'] <;> norm_num <;> ring

def adjustment (C V : ℝ) (a : ℝ) := 1 - C/2*V*a + (C/2*V)^2

theorem exp_charge (hs : Signs e S) (hw : ∀ j, 1 ≤ w j) (hi : i ∈ S)
    (hg : 0 ≤ G) (hc : 0 ≤ C) (he : C * ∑ j ∈ S, w j ≤ 2) :
    ask S e G C w i ≤ G * exp (C/2 * ∑ j ∈ S, w j) *
      (w i * adjustment C (signed S e w) (e i)) := by
  have hh : |e i| = 1 := by rcases hs.all _ hi with h|h <;> rw [h] <;> simp
  let V := signed S e w
  let x := -(C/2*V)*e i
  have hx : |x| ≤ 1 := by
    unfold x
    rw [abs_mul,hh,mul_one,abs_neg,abs_mul,abs_of_nonneg (by positivity : 0 ≤ C/2)]
    linarith only [mul_le_mul_of_nonneg_left (signed_cap hs hw) hc,he]
  have hv : exp x ≤ adjustment C V (e i) := by
    have ht := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le hx)).2
    rw [show x^2=(C/2*V)^2 by rw [← sq_abs x]; unfold x; rw [abs_mul,hh,mul_one,abs_neg,sq_abs]] at ht
    unfold adjustment
    unfold x at ht
    linarith only [ht]
  rw [ask,opp_eq hs hi,show C*((∑ j ∈ S, w j)/2-e i*signed S e w/2) =
    C/2*(∑ j ∈ S, w j)+x by unfold x V; ring,exp_add]
  have h₁ := zero_le_one.trans (hw i)
  linarith only [mul_le_mul_of_nonneg_left hv
    (show 0 ≤ w i * (G*exp (C/2 * ∑ j ∈ S, w j)) by positivity)]

end QXY.Cascade
