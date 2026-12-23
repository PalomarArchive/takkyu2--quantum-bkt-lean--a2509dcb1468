module

public import QXY.Words
import Mathlib.Tactic.Ring

/-! Twist Fourier series obtained from the microscopic hopping matrices. -/

@[expose] public section
noncomputable section

open Classical Finset Matrix NormedSpace
open scoped Matrix.Norms.Operator

namespace QXY

variable {m n : ℕ}

def angleHop (m : ℕ) (i : Bool) (θ : ℝ) (a : Arc n) : COp m n :=
  phase θ (cross i a) • (hop m a).map Complex.ofReal

theorem angle_chain (m : ℕ) (i : Bool) (θ : ℝ) (u : List (Arc n)) :
    (u.map (angleHop m i θ)).prod = phase θ (wind i u) •
      Complex.ofRealHom.mapMatrix (chain m u) := by
  induction u with
  | nil => simp [wind, phase, chain_nil]
  | cons a u h =>
    rw [List.map_cons, List.prod_cons, h, angleHop, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      chain_cons, map_mul, show wind i (a :: u) = cross i a + wind i u from rfl, phase_add]
    rfl

theorem trace_realMap {I : Type} [Fintype I] [DecidableEq I] (A : Matrix I I ℝ) :
    (Complex.ofRealHom.mapMatrix A).trace = (A.trace : ℂ) := by
  simp [trace, Complex.ofReal_sum]

theorem angle_moment (m n : ℕ) (J β : ℝ) (i : Bool) (θ : ℝ) (l : ℕ) :
    (((-(β : ℂ)) • twistedH m n J i θ) ^ l).trace.re =
      ∑ p : Fin l → Arc n,
        ((β * J) ^ l * (chain m (List.ofFn p)).trace) *
         Real.cos (θ * wind i (List.ofFn p)) := by
  change (((-(β : ℂ)) • ((-(J : ℂ)) • ∑ a : Arc n, angleHop m i θ a)) ^ l).trace.re = _
  rw [smul_smul, neg_mul_neg, ← Complex.ofReal_mul, smul_pow, ordered_pow,
    Finset.smul_sum, trace_sum, Complex.re_sum]
  refine sum_congr rfl fun p _ => ?_
  rw [angle_chain, trace_smul, trace_smul, trace_realMap, smul_eq_mul, smul_eq_mul,
    ← Complex.ofReal_pow, Complex.re_ofReal_mul, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, sub_zero, phase_re]
  ring

def closed (m : ℕ) (c : ℝ) (u : List (Arc n)) : ℝ := bare c (1 : Op m n) u

theorem closed_nn {c : ℝ} (hc : 0 ≤ c) (m : ℕ) (u : List (Arc n)) : 0 ≤ closed m c u :=
  bare_nn hc positive_one u

def oscillation (i : Bool) (θ : ℝ) (u : List (Arc n)) := Real.cos (θ * wind i u)

theorem angle_sum (m n : ℕ) (J β : ℝ) (i : Bool) (θ : ℝ) :
    HasSum (fun l => level (n := n) l (fun u => closed m (β * J) u * oscillation i θ u))
      (twistedZ m n J β i θ) := by
  have h := Complex.reCLM.hasSum
    (exp_series_hasSum_exp' (𝕂 := ℝ) ((-(β : ℂ)) • twistedH m n J i θ)).matrix_trace
  refine h.congr_fun fun l => ?_
  change _ = (((l.factorial : ℝ)⁻¹ • ((-(β : ℂ)) • twistedH m n J i θ) ^ l).trace).re
  rw [trace_smul, Complex.smul_re, smul_eq_mul, angle_moment, Finset.mul_sum]
  simp only [level, closed, bare, wt, factor_const, List.length_ofFn, mul_one, oscillation, mul_assoc]

theorem zero_angle (m n : ℕ) (J β : ℝ) (i : Bool) :
    twistedZ m n J β i 0 = Z m n J β := by
  refine (angle_sum m n J β i 0).unique ?_
  simpa only [oscillation, zero_mul, Real.cos_zero, mul_one, closed] using closed_sum m n J β

theorem angle_even (m n : ℕ) (J β : ℝ) (i : Bool) (θ : ℝ) :
    twistedZ m n J β i (-θ) = twistedZ m n J β i θ := by
  refine (angle_sum m n J β i (-θ)).unique ?_
  simpa only [oscillation, neg_mul, Real.cos_neg] using angle_sum m n J β i θ

theorem angle_periodic (m n : ℕ) (J β : ℝ) (i : Bool) :
    Function.Periodic (twistedZ m n J β i) (2 * Real.pi) := by
  intro θ
  refine (angle_sum m n J β i (θ + 2 * Real.pi)).unique ?_
  refine (angle_sum m n J β i θ).congr_fun fun l => sum_congr rfl fun p _ => ?_
  have h (z : ℤ) : Real.cos ((θ + 2 * Real.pi) * z) = Real.cos (θ * z) := by
    rw [add_mul, mul_comm (2 * Real.pi), Real.cos_add_int_mul_two_pi]
  simp only [oscillation, h]

theorem angle_le {J β : ℝ} (hJ : 0 ≤ J) (hβ : 0 ≤ β) (m n : ℕ) (i : Bool) (θ : ℝ) :
    twistedZ m n J β i θ ≤ Z m n J β := by
  refine hasSum_le (fun l => level_mono (fun u => ?_) l)
    (angle_sum m n J β i θ) (closed_sum m n J β)
  exact mul_le_of_le_one_right (closed_nn (mul_nonneg hβ hJ) m u) (Real.cos_le_one _)

theorem D_range {J β : ℝ} (hJ : 0 ≤ J) (hβ : 0 ≤ β) (m n : ℕ) (i : Bool) :
    0 ≤ D m n J β i ∧ D m n J β i < 1 := by
  have hz := Z_pos hJ hβ m n
  exact ⟨sub_nonneg.mpr ((div_le_one hz).mpr (angle_le hJ hβ _ _ _ _)),
    sub_lt_self _ (div_pos (twistedZ_pos ..) hz)⟩

end QXY
