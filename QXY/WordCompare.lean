module

public import QXY.WordCone
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Two termwise comparisons for trace-positive words. A real sign on each occurrence
can only reduce the loss under an additional unitary phase. -/

@[expose] public section
noncomputable section

open Classical Matrix NormedSpace Finset
open scoped Matrix.Norms.Operator

namespace QXY

variable {D I L : Type} [Fintype D] [DecidableEq D] [Fintype I]

omit [Fintype I] in
theorem good_generated {F : L → Mat D ℂ} {M : I → Mat D ℂ} (h : TraceGood F)
    (g : ∀ i, Generated F (M i)) : TraceGood M := by
  intro w
  apply Generated.trace _ h
  induction w with
  | nil => exact .one
  | cons i w ih => exact (g i).mul ih

def install (c : ℝ) (M : I → Mat D ℂ) (u : I → ℂ) :=
  (c:ℂ) • ∑ i, u i • M i

def realZ (c : ℝ) (M : I → Mat D ℂ) (u : I → ℂ) :=
  (exp (install c M u)).trace.re

def wordProd (u : I → ℂ) (w : List I) := (w.map u).prod

omit [Fintype I] in
theorem install_word (M : I → Mat D ℂ) (u : I → ℂ) (w : List I) :
    (w.map (fun i => u i • M i)).prod = wordProd u w • (w.map M).prod := by
  induction w with
  | nil => simp [wordProd]
  | cons a w ih =>
    rw [List.map_cons,List.prod_cons,ih,Matrix.smul_mul,Matrix.mul_smul,smul_smul]
    rfl

def wordCoefficient (c : ℝ) (M : I → Mat D ℂ) (n : ℕ) (p : Fin n → I) :=
  (n.factorial:ℝ)⁻¹ * c ^ n * ((List.ofFn p).map M).prod.trace.re

variable {c : ℝ} {M : I → Mat D ℂ} {u : I → ℂ}

omit [Fintype I] in
theorem wordCoefficient_nn (hc : 0 ≤ c) (h : TraceGood M) (n : ℕ) (p : Fin n → I) :
    0 ≤ wordCoefficient c M n p :=
  mul_nonneg (by positivity) (h _).re

theorem realZ_sum (c : ℝ) (h : TraceGood M) (u : I → ℂ) :
    HasSum (fun n => ∑ p : Fin n → I, wordCoefficient c M n p * (wordProd u (List.ofFn p)).re)
      (realZ c M u) := by
  have ht := Complex.reCLM.hasSum
    (exp_series_hasSum_exp' (𝕂 := ℝ) (install c M u)).matrix_trace
  refine ht.congr_fun fun n => ?_
  change _ = (((n.factorial:ℝ)⁻¹ • install c M u ^ n).trace).re
  rw [install,smul_pow,ordered_pow,Finset.smul_sum,Finset.smul_sum,trace_sum,Complex.re_sum]
  refine sum_congr rfl fun p _ => ?_
  rw [install_word,trace_smul,trace_smul,trace_smul,Complex.smul_re,smul_eq_mul,smul_eq_mul,
    smul_eq_mul,← Complex.ofReal_pow,Complex.re_ofReal_mul,Complex.mul_re,(h _).im,
    mul_zero,sub_zero,wordCoefficient]
  ring

omit [Fintype I] in
theorem wordProd_one (w : List I) : wordProd (fun _ => 1) w = 1 := by
  induction w <;> simp_all [wordProd]

omit [Fintype I] in
theorem wordProd_norm (h : ∀ i, ‖u i‖ ≤ 1) (w : List I) : ‖wordProd u w‖ ≤ 1 := by
  induction w with
  | nil => simp [wordProd]
  | cons i w ih =>
    change ‖u i * wordProd u w‖ ≤ 1
    rw [norm_mul]
    exact (mul_le_mul (h i) ih (norm_nonneg _) zero_le_one).trans_eq (one_mul _)

omit [Fintype I] in
theorem wordProd_mul (u v : I → ℂ) (w : List I) :
    wordProd (fun i => u i * v i) w = wordProd u w * wordProd v w := by
  simp [wordProd]

omit [Fintype I] in
theorem wordProd_sign {e : I → ℂ} (he : ∀ i, e i = 1 ∨ e i = -1) (w : List I) :
    wordProd e w = 1 ∨ wordProd e w = -1 := by
  induction w with
  | nil => simp [wordProd]
  | cons a w ih =>
    rw [show wordProd e (a::w) = e a * wordProd e w from rfl]
    rcases ih with h|h <;> rcases he a with g|g <;> simp [h,g]

theorem realZ_upper (hc : 0 ≤ c) (h : TraceGood M) (hu : ∀ i, ‖u i‖ ≤ 1) :
    realZ c M u ≤ realZ c M (fun _ => 1) := by
  refine hasSum_le (fun n => sum_le_sum fun p _ => ?_) (realZ_sum c h u) (realZ_sum c h _)
  rw [wordProd_one,Complex.one_re]
  exact mul_le_mul_of_nonneg_left (Complex.re_le_norm _ |>.trans (wordProd_norm hu _))
    (wordCoefficient_nn hc h n p)

theorem realZ_loss (hc : 0 ≤ c) (h : TraceGood M) (hu : ∀ i, ‖u i‖ ≤ 1)
    {e : I → ℂ} (he : ∀ i, e i = 1 ∨ e i = -1) :
    realZ c M e - realZ c M (fun i => e i * u i) ≤
      realZ c M (fun _ => 1) - realZ c M u := by
  refine hasSum_le (fun n => ?_) ((realZ_sum c h _).sub (realZ_sum c h _))
    ((realZ_sum c h _).sub (realZ_sum c h _))
  rw [← sum_sub_distrib,← sum_sub_distrib]
  refine sum_le_sum fun p _ => ?_
  rw [wordProd_mul,wordProd_one,← mul_sub,← mul_sub]
  apply mul_le_mul_of_nonneg_left _ (wordCoefficient_nn hc h n p)
  rcases wordProd_sign he (List.ofFn p) with g|g
  · rw [g,one_mul]
  rw [g,neg_one_mul,Complex.neg_re,Complex.neg_re,neg_sub_neg,← neg_sub,Complex.one_re]
  exact neg_le_self (sub_nonneg.mpr ((Complex.re_le_norm _).trans (wordProd_norm hu _)))

end QXY
