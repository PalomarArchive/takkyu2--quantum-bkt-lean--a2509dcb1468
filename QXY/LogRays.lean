module

public import QXY.Rays
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A supporting line for the logarithm of a finite exponential sum. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Pulse

open QXY.Rough Real
variable {l : List Node} {x y z : ℝ}

def tiltMean (l : List Node) (x : ℝ) :=
  (∑ j : Index l, coeff (l.get j.1)*Real.exp (slope l j * x)*slope l j) / rays l x

theorem slope_line (hp : 0 < rays l x) (hy : 0 < rays l y) :
    (y-x)*tiltMean l x ≤ Real.log (rays l y) - Real.log (rays l x) := by
  let a := Real.log (rays l y) - Real.log (rays l x)
  have he : rays l y = rays l x * Real.exp a := by
    unfold a
    rw [Real.exp_sub,Real.exp_log hy,Real.exp_log hp,
      mul_div_cancel₀ _ hp.ne']
  have hb (j : Index l) :
      coeff (l.get j.1)*Real.exp (slope l j*x)*(1 + (slope l j*(y-x)-a)) ≤
        coeff (l.get j.1)*Real.exp (slope l j*y) * (Real.exp a)⁻¹ := by
    refine (mul_le_mul_of_nonneg_left (show 1 + _ ≤ Real.exp (slope l j*(y-x)-a) by linarith [Real.add_one_le_exp (slope l j*(y-x)-a)])
      (mul_nonneg (coeff_nn _) (Real.exp_pos _).le)).trans_eq ?_
    rw [mul_assoc,← Real.exp_add,← Real.exp_neg,mul_assoc,← Real.exp_add]
    congr 2
    ring
  have h := sum_le_sum (s:=univ) fun j _ => hb j
  have hv : rays l y * (Real.exp a)⁻¹ = rays l x := by
    rw [he,mul_inv_cancel_right₀ (Real.exp_pos _).ne']
  rw [← sum_mul] at h
  change _ ≤ rays l y * (Real.exp a)⁻¹ at h
  rw [hv] at h
  simp only [mul_add,mul_sub,mul_one,← mul_assoc,sum_add_distrib,sum_sub_distrib,← sum_mul] at h
  unfold tiltMean
  rw [← mul_div_assoc,div_le_iff₀ hp]
  change _ ≤ a * _
  unfold rays at *
  linarith only [h]

theorem chord (hp : ∀ v, 0 < rays l v) {s : ℝ} (hs : 0 ≤ s) (ht : s ≤ 1)
    (h : z = (1-s)*x+s*y) :
    Real.log (rays l z) ≤ (1-s)*Real.log (rays l x)+s*Real.log (rays l y) := by
  linarith only [mul_le_mul_of_nonneg_left (slope_line (hp z) (hp x)) (sub_nonneg.mpr ht),
    mul_le_mul_of_nonneg_left (slope_line (hp z) (hp y)) hs,
    congrArg (· * tiltMean l z) h]

end QXY.Pulse
