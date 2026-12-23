module

public import QXY.ProductLimit
public import QXY.TraceBoard
public import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Exponential insertion bound via reflection and the Lie product limit. -/

@[expose] public section
noncomputable section

open Classical Filter Topology Matrix NormedSpace Finset
open scoped Matrix.Norms.Operator

namespace QXY

variable {I : Type} [Fintype I] [DecidableEq I] {A B : Matrix I I ℝ} {r : ℝ}

theorem trace_switch_pow (A B : Matrix I I ℝ) (k : ℕ) :
    ((A*B)^k).trace = ((B*A)^k).trace := by
  cases k with
  | zero => simp
  | succ k =>
    have h : SemiconjBy A (B*A) (A*B) := (mul_assoc ..).symm
    rw [pow_succ, ← mul_assoc, ← (h.pow_right k).eq, mul_assoc, trace_mul_comm,
      mul_assoc, pow_succ]

theorem trace_long (A : Matrix I I ℝ) (k : ℕ) (hk : 0 < k) :
    (A^k * (A^k)ᵀ).trace ≤ ((A * Aᵀ)^k).trace := by
  let s : Finset (Matrix I I ℝ) := {A,Aᵀ}
  have hs : Board.Stable s := by
    intro a ha
    simp only [s, mem_insert, mem_singleton] at ha ⊢
    rcases ha with rfl | rfl <;> simp
  have h : A ∈ s := by simp [s]
  have w := Board.power h k
  obtain ⟨a,ha,e⟩ := Board.maximum hs hk (Board.combine w (Board.reflect hs w))
  simp only [s, mem_insert, mem_singleton] at ha
  rcases ha with rfl | rfl
  · exact e
  · rwa [transpose_transpose, trace_switch_pow] at e

theorem product_exp [Nonempty I] (A B : Matrix I I ℝ) :
    Tendsto (fun k => (exp (dt k • A) * exp (dt k • B)) ^ k)
      atTop (𝓝 (exp (A + B))) := by
  apply product_limit (f := fun t : ℝ => exp (t • A) * exp (t • B))
  · simpa using! (hasDerivAt_exp_smul_const A (0 : ℝ)).fun_mul (hasDerivAt_exp_smul_const B 0)
  · simp

theorem split_exp [Nonempty I] (A : Matrix I I ℝ) :
    (exp A * (exp A)ᵀ).trace ≤ (exp (A + Aᵀ)).trace := by
  have ht := (continuous_id.matrix_trace.tendsto _).comp (product_exp A Aᵀ)
  apply ge_of_tendsto ht
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with k hk
  have h : exp (dt k • A) ^ k = exp A := by
    rw [← Matrix.exp_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, dt,
      mul_inv_cancel₀ (by positivity : (k : ℝ) ≠ 0), one_smul]
  have e := trace_long (exp (dt k • A)) k hk
  rw [h, ← Matrix.exp_transpose (dt k • A), transpose_smul] at e
  exact e

omit [DecidableEq I] in
theorem sandwich_bound (h : Bound B r) (A : Matrix I I ℝ) (i : I) :
    2 * (A * B * A) i i ≤ r * ((A*Aᵀ) i i + (Aᵀ*A) i i) := by
  have h₁ (p q : I) :
      2 * ((A i p * B p q) * A q i) ≤ A i p ^ 2 * B p q + A q i ^ 2 * B p q := by
    nlinarith [mul_nonneg (sq_nonneg (A i p - A q i)) (h.1 p q)]
  simp only [Matrix.mul_apply, transpose_apply, Finset.sum_mul, Finset.mul_sum]
  refine (sum_le_sum (fun q _ => sum_le_sum (fun p _ => h₁ p q))).trans ?_
  simp only [Finset.sum_add_distrib]
  rw [mul_add, Finset.mul_sum, Finset.mul_sum, sum_comm]
  refine add_le_add (sum_le_sum fun p _ => ?_) (sum_le_sum fun q _ => ?_)
  · rw [← Finset.mul_sum, ← sq, mul_comm r]
    exact mul_le_mul_of_nonneg_left (h.2.1 p) (sq_nonneg _)
  · rw [← Finset.mul_sum, ← sq, mul_comm r]
    exact mul_le_mul_of_nonneg_left (h.2.2 q) (sq_nonneg _)

omit [DecidableEq I] in
theorem trace_sandwich (h : Bound B r) (A : Matrix I I ℝ) :
    (A * A * B).trace ≤ r * (A*Aᵀ).trace := by
  have e := sum_le_sum (s := univ) fun i _ => sandwich_bound h A i
  rw [← Finset.mul_sum, ← Finset.mul_sum, sum_add_distrib] at e
  change 2 * (A*B*A).trace ≤ r * ((A*Aᵀ).trace + (Aᵀ*A).trace) at e
  rw [trace_mul_cycle, trace_mul_comm Aᵀ] at e
  linarith

def symmPart (A : Matrix I I ℝ) := (1/2 : ℝ) • A + (1/2 : ℝ) • Aᵀ

theorem exp_half (A : Matrix I I ℝ) :
    exp ((1/2 : ℝ) • A) * exp ((1/2 : ℝ) • A) = exp A := by
  rw [← Matrix.exp_add_of_commute _ _ (Commute.refl _), ← add_smul, show
    (1/2 : ℝ) + 1/2 = 1 by norm_num, one_smul]

theorem insertion [Nonempty I] (h : Bound B r) (hr : 0 ≤ r) (A : Matrix I I ℝ) :
    (exp A * B).trace ≤ r * (exp (symmPart A)).trace := by
  rw [← exp_half A]
  refine (trace_sandwich h _).trans (mul_le_mul_of_nonneg_left ?_ hr)
  simpa only [transpose_smul, symmPart] using split_exp ((1/2 : ℝ) • A)

theorem symmetric_insertion (h : Bound B r) (ha : A.IsSymm) :
    (exp A * B).trace ≤ r * (exp A).trace := by
  have e := trace_sandwich h (exp ((1/2 : ℝ) • A))
  rwa [← Matrix.exp_transpose, transpose_smul, ha.eq, exp_half] at e

end QXY
