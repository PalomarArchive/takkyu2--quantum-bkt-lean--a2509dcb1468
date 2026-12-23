module

public import QXY.TwoCuts
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The winding variance is bounded by the curvature of the real seam tilt.
This needs no analytic continuation in a volume-dependent neighborhood. -/

@[expose] public section
noncomputable section

open Classical Matrix Finset NormedSpace
open scoped Matrix.Norms.Operator

namespace QXY

variable {m n k : ℕ} {J β : ℝ}

theorem sym_curve {f g : ℝ → ℝ} {a : ℝ} (h : ∀ t, HasDerivAt f (g t) t)
    (ha : HasDerivAt g a 0) :
    Curvature (fun t => f t + f (-t) - 2*f 0) (2*a) := by
  refine ⟨by simp only [neg_zero]; ring,fun t => g t - g (-t),by simp,fun t => ?_,?_⟩
  · have ht := (h (-t)).comp t (hasDerivAt_id' t).neg
    simpa only [Function.comp_def,mul_neg,mul_one,sub_eq_add_neg] using!
      ((h t).add ht).sub_const (2*f 0)
  have h' : HasDerivAt g a (-(0:ℝ)) := by simpa
  have he := ha.sub (h'.comp 0 (hasDerivAt_id' (0:ℝ)).neg)
  simpa only [Function.comp_def,mul_neg,mul_one,sub_neg_eq_add,two_mul] using! he

theorem sq_curve (a : ℝ) : Curvature (fun t => t^2 * a) (2*a) := by
  refine ⟨by simp,fun t => (2*t)*a,by simp,fun t => ?_,?_⟩
  · simpa only [sq,two_mul,one_mul,mul_one] using! ((hasDerivAt_id' t).fun_mul (hasDerivAt_id' t)).mul_const a
  simpa using ((hasDerivAt_id' (0:ℝ)).const_mul 2).mul_const a

theorem tilt_curve (hk : k+1 < side n) (m : ℕ) (c : ℝ) :
    Curvature (fun t => tiltTrace m n c t + tiltTrace m n c (-t) - 2*tiltTrace m n c 0)
      (2 * response c (force m c (gateLine (side n - 1))) (force (n := n) m c (gateLine k))) := by
  apply sym_curve (fun t => tiltTrace_deriv hk m c t)
  have h := duhamel_deriv (realTilt_deriv m n c 0)
  rw [realTilt_zero,tiltCurrent_zero] at h
  exact (observe (force m c (gateLine k))).hasFDerivAt.comp_hasDerivAt 0 h

theorem exp_pair_ge (x : ℝ) : x^2 ≤ Real.exp x + Real.exp (-x) - 2 := by
  have h : (x/2)^2 ≤ (Real.sinh (x/2))^2 := by
    rcases le_total 0 (x/2) with hx|hx
    · exact pow_le_pow_left₀ hx (Real.self_le_sinh_iff.mpr hx) _
    rw [← neg_sq (x/2),← neg_sq (Real.sinh _)]
    exact pow_le_pow_left₀ (neg_nonneg.mpr hx) (neg_le_neg (Real.sinh_le_self_iff.mpr hx)) _
  rw [Real.sinh_eq] at h
  have h₁ : Real.exp (x/2) * Real.exp (-(x/2)) = 1 := by rw [← Real.exp_add,add_neg_cancel,Real.exp_zero]
  have h₂ : Real.exp (x/2)^2 = Real.exp x := by rw [sq,← Real.exp_add,add_halves]
  have h₃ : Real.exp (-(x/2))^2 = Real.exp (-x) := by rw [sq,← Real.exp_add,← neg_add,add_halves]
  linarith only [h,h₁,h₂,h₃]

theorem realField_factor (c t : ℝ) (u : List (Arc n)) :
    factor (realField c t) u = factor (fun _ => c) u * Real.exp (t * wind false u) := by
  induction u with
  | nil => simp [factor,wind]
  | cons a u ih =>
    change realField c t a * factor (realField c t) u =
      c * factor (fun _ => c) u * Real.exp (t * ((cross false a + wind false u : ℤ):ℝ))
    rw [ih,Int.cast_add,mul_add,Real.exp_add,realField]
    ring

theorem tilt_sum (m n : ℕ) (c t : ℝ) :
    HasSum (fun l => level (n := n) l (fun u =>
      closed m c u * Real.exp (t * wind false u))) (tiltTrace m n c t) := by
  have h := level_sum (realField c t) (1 : Op m n)
  rw [mul_one] at h
  refine h.congr_fun fun l => sum_congr rfl fun p _ => ?_
  simp only [closed,bare,wt,realField_factor]
  ring

theorem response_U (hc : 0 ≤ β*J) (hk : k+1 < side n) (m : ℕ) :
    U m n J β false * Z m n J β ≤
      response (β*J) (force m (β*J) (gateLine (side n-1))) (force (n := n) m (β*J) (gateLine k)) := by
  have h := (sq_curve (U m n J β false * Z m n J β)).compare (tilt_curve hk m (β*J))
  suffices he : ∀ t, t^2 * (U m n J β false * Z m n J β) ≤
      tiltTrace m n (β*J) t + tiltTrace m n (β*J) (-t) - 2*tiltTrace m n (β*J) 0 by
    linarith only [h he]
  intro t
  apply hasSum_le _ ((moment_sum hc m n false).mul_left (t^2))
    (((tilt_sum m n (β*J) t).add (tilt_sum m n (β*J) (-t))).sub
      ((tilt_sum m n (β*J) 0).mul_left 2))
  intro l
  simp only [level,moment,zero_mul,Real.exp_zero,mul_one,Finset.mul_sum,← sum_add_distrib,
    ← sum_sub_distrib]
  refine sum_le_sum fun p _ => ?_
  rw [neg_mul]
  linarith only [mul_le_mul_of_nonneg_left (exp_pair_ge (t * wind false (List.ofFn p)))
    (closed_nn hc m (List.ofFn p))]

end QXY
