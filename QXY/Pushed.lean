module

public import QXY.Spread
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! An energy bound after an arbitrary operation, using the original row and column bounds. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Polar

open QXY.Ray QXY.Rough Matrix NormedSpace
open scoped Matrix.Norms.Operator

variable {I : Type} [Fintype I] [DecidableEq I] {A B : Matrix I I ℝ}

variable {r : ℝ}

omit [DecidableEq I] in
theorem square_bound (h : Bound B r) (A : Matrix I I ℝ) (i : I) :
    2 * (A * B * Aᵀ) i i ≤ r * ((A*Aᵀ) i i + (A*Aᵀ) i i) := by
  have h₁ (p q : I) :
      2 * ((A i p * B p q) * A i q) ≤ A i p ^ 2 * B p q + A i q ^ 2 * B p q := by
    nlinarith [mul_nonneg (sq_nonneg (A i p - A i q)) (h.1 p q)]
  simp only [Matrix.mul_apply, transpose_apply, Finset.sum_mul, Finset.mul_sum]
  refine (sum_le_sum (fun q _ => sum_le_sum (fun p _ => h₁ p q))).trans ?_
  simp only [Finset.sum_add_distrib]
  rw [mul_add, Finset.mul_sum, sum_comm]
  refine add_le_add (sum_le_sum fun p _ => ?_) (sum_le_sum fun q _ => ?_)
  · rw [← Finset.mul_sum, ← sq, mul_comm r]
    exact mul_le_mul_of_nonneg_left (h.2.1 p) (sq_nonneg _)
  · rw [← Finset.mul_sum, ← sq, mul_comm r]
    exact mul_le_mul_of_nonneg_left (h.2.2 q) (sq_nonneg _)


omit [DecidableEq I] in
theorem metric_square (h : Bound B r) (T : Matrix I I ℝ) :
    (T*B*Tᵀ).trace ≤ r * (T*Tᵀ).trace := by
  have e := sum_le_sum (s := univ) fun i _ => square_bound h T i
  rw [← Finset.mul_sum,← Finset.mul_sum,sum_add_distrib] at e
  change 2 * (T*B*Tᵀ).trace ≤ r * ((T*Tᵀ).trace + (T*Tᵀ).trace) at e
  linarith

theorem trace_operation (h : Bound B r) (ha : A.IsSymm) (T : Matrix I I ℝ) :
    (exp A * (Tᵀ * B * T)).trace ≤ r*(exp A * (Tᵀ * T)).trace := by
  let H := exp ((1/2:ℝ) • A)
  have hh : Hᵀ = H := by
    unfold H
    rw [← Matrix.exp_transpose,transpose_smul,ha.eq]
  have hv := metric_square h (H*Tᵀ)
  rw [transpose_mul,transpose_transpose,hh,← Matrix.mul_assoc _ T H,← Matrix.mul_assoc _ T H,
    trace_mul_comm _ H,trace_mul_comm _ H,
    ← Matrix.mul_assoc H _ T,← Matrix.mul_assoc H _ T,
    ← Matrix.mul_assoc H _ B,← Matrix.mul_assoc H _ Tᵀ,
    show H*H = exp A from exp_half _] at hv
  simpa only [Matrix.mul_assoc] using hv

theorem Mixer.safe (K : Mixer I) (h : Bound B r) (ha : A.IsSymm) :
    (exp A*K.pull B).trace ≤ r*(exp A*K.input).trace := by
  rw [pull,pull_one,Finset.mul_sum,Finset.mul_sum,trace_sum,trace_sum,Finset.mul_sum]
  exact sum_le_sum fun _ _ => trace_operation h ha _

omit [DecidableEq I] in
theorem nonnegative_trace (ha : PositiveEntries A) {C : Matrix I I ℝ}
    (he : ∀ i j, B i j ≤ C i j) : (A*B).trace ≤ (A*C).trace := by
  simp only [trace,diag_apply,Matrix.mul_apply]
  exact sum_le_sum fun i _ => sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (he _ _) (ha _ _)

end QXY.Polar
