module

public import QXY.Boundary
import Mathlib.Tactic.Linarith

/-! A common Duhamel estimate for local rotations and two separated twists. -/

@[expose] public section
noncomputable section

open Classical Matrix Finset NormedSpace intervalIntegral
open scoped Matrix.Norms.Operator

namespace QXY

variable {I : Type} [Fintype I] [DecidableEq I] {m n : ℕ} {c M : ℝ}

def observe (B : Mat I ℝ) : Mat I ℝ →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap {
    toFun := fun A => (A*B).trace
    map_add' := by intro A C; simp [add_mul]
    map_smul' := by intro r A; simp
  }

theorem observe_eq (A B : Mat I ℝ) : observe B A = (A*B).trace := rfl

def response (c : ℝ) (A B : Op m n) :=
  (duhamel (kinetic m n c) A (kinetic m n c) * B).trace

theorem response_bound (hc : 0 ≤ c) (A B : Op m n)
    (h : ∀ r s : ℝ, 0 ≤ r → 0 ≤ s → r+s = c → |timeTrace r s A B| ≤ M) :
    |response c A B| ≤ M := by
  let K := kinetic m n c
  have e := (observe B).intervalIntegral_comp_comm
    ((bridge_cont K A K).intervalIntegrable (0 : ℝ) 1 (μ := MeasureTheory.volume))
  change (∫ t in (0:ℝ)..1, (bridge K A K t * B).trace) = response c A B at e
  rw [← e,← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le_const (C := M) ?_).trans_eq (by simp)
  intro t ht
  rw [Set.uIoc_of_le zero_le_one] at ht
  rw [Real.norm_eq_abs,bridge]
  unfold K
  rw [kinetic_scale,kinetic_scale]
  exact h (t*c) ((1-t)*c) (mul_nonneg ht.1.le hc) (mul_nonneg (sub_nonneg.mpr ht.2) hc)
    (by ring)

theorem response_comm (c : ℝ) (Q B : Op m n) :
    response c (commOp Q (kinetic m n c)) B = -(evol m n c * commOp Q B).trace := by
  let K := kinetic m n c
  have he : commOp Q K = (-1:ℝ) • (K*Q-Q*K) := by rw [commOp,neg_smul,one_smul,neg_sub]
  change (duhamel K (commOp Q K) K * B).trace = -(exp K * _).trace
  rw [he,duhamel_smul,duhamel_eval,neg_smul,one_smul,neg_mul,trace_neg,sub_mul,
    trace_sub,commOp,mul_sub,trace_sub,trace_mul_cycle (Q) (exp K) B,
    trace_mul_comm (B*Q)]
  simp only [Matrix.mul_assoc]

theorem ward (c : ℝ) (m : ℕ) {f : Site n → ℝ} {x y : Site n} (hx : f x = 1) (hy : f y = 0) :
    response c (force m c (bondGrad f)) (sx m y * sr m x) =
      -(equalCorr m c y x * part m n c) := by
  rw [← comm_kinetic,response_comm,comm_product,comm_x,comm_r,hx,hy,zero_smul,one_smul,
    zero_mul,zero_add,equal_part]

def supportSize (g : Bond n → ℝ) := (univ.filter (fun e => g e ≠ 0)).card

theorem force_bound {r s : ℝ} (hc : 0 ≤ c) (A : Op m n) (g : Bond n → ℝ)
    (hg : ∀ e, |g e| ≤ 1)
    (h : ∀ e : Bond n, g e ≠ 0 → |timeTrace r s A (current m (tip e) e.1)| ≤ M) :
    |timeTrace r s A (force m c g)| ≤ c * (supportSize g * M) := by
  have he : timeTrace r s A (force m c g) =
      c * ∑ e, g e * timeTrace r s A (current m (tip e) e.1) := by
    simp only [timeTrace,fourTrace,force,Matrix.mul_smul,Finset.mul_sum,trace_smul,
      trace_sum,smul_eq_mul]
  rw [he,abs_mul,abs_of_nonneg hc]
  apply mul_le_mul_of_nonneg_left _ hc
  rw [← sum_filter_of_ne (p := fun e => g e ≠ 0) (by
    intro e _ h'
    exact left_ne_zero_of_mul h')]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [supportSize,← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun e he => ?_
  rw [abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (hg e)).trans (h e (mem_filter.mp he).2)

end QXY
