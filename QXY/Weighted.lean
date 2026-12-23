module

public import QXY.SiteTensor
public import QXY.Fourier
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Inhomogeneous bonds. The unnormalized deficit is monotone in every directed weight. -/

@[expose] public section
noncomputable section

open Classical Matrix NormedSpace Finset
open scoped Matrix.Norms.Operator

namespace QXY

variable {m n : ℕ} {w v : Arc n → ℝ}

def wave (m : ℕ) (w : Arc n → ℝ) (i : Bool) (θ : ℝ) : COp m n :=
  ∑ a, (w a : ℂ) • angleHop m i θ a

def value (m : ℕ) (w : Arc n → ℝ) (i : Bool) (θ : ℝ) :=
  (exp (wave m w i θ)).trace.re

theorem wave_symm (m : ℕ) (hs : ∀ a, w (rev a) = w a) (i : Bool) (θ : ℝ) :
    (wave m w i θ).IsHermitian := by
  rw [Matrix.IsHermitian, wave, conjTranspose_sum,
    ← sum_rev (fun a => (w a : ℂ) • angleHop m i θ a)]
  refine sum_congr rfl fun a _ => ?_
  rw [angleHop, angleHop, conjTranspose_smul, conjTranspose_smul,
    real_conjTranspose, hop_transpose, hs, cross_rev, phase_neg]
  simp

theorem value_pos (m : ℕ) (hs : ∀ a, w (rev a) = w a) (i : Bool) (θ : ℝ) :
    0 < value m w i θ := (exp_hermitian_strict (wave_symm m hs i θ)).1

theorem value_complex (m : ℕ) (hs : ∀ a, w (rev a) = w a) (i : Bool) (θ : ℝ) :
    (value m w i θ : ℂ) = (exp (wave m w i θ)).trace :=
  Complex.ext rfl (exp_hermitian_strict (wave_symm m hs i θ)).2.symm

theorem wave_const (m n : ℕ) (J β : ℝ) (i : Bool) (θ : ℝ) :
    wave (n := n) m (fun _ => β*J) i θ = (-(β : ℂ)) • twistedH m n J i θ := by
  rw [wave, twistedH, smul_smul, neg_mul_neg, Finset.smul_sum, Complex.ofReal_mul]
  rfl

theorem value_const (m n : ℕ) (J β : ℝ) (i : Bool) (θ : ℝ) :
    value (n := n) m (fun _ => β*J) i θ = twistedZ m n J β i θ := by
  rw [value, wave_const]
  rfl

theorem wave_product (m : ℕ) (w : Arc n → ℝ) (i : Bool) (θ : ℝ) (u : List (Arc n)) :
    (u.map fun a => (w a : ℂ) • angleHop m i θ a).prod =
      (factor w u : ℂ) • (u.map (angleHop m i θ)).prod := by
  induction u with
  | nil => simp [factor]
  | cons a u ih =>
    rw [List.map_cons, List.prod_cons, ih, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      show factor w (a::u) = w a * factor w u from rfl, Complex.ofReal_mul]
    rfl

theorem value_sum (m : ℕ) (w : Arc n → ℝ) (i : Bool) (θ : ℝ) :
    HasSum (fun l => level l (fun u => wt w (1 : Op m n) u * oscillation i θ u))
      (value m w i θ) := by
  have h := Complex.reCLM.hasSum
    (exp_series_hasSum_exp' (𝕂 := ℝ) (wave m w i θ)).matrix_trace
  refine h.congr_fun fun l => ?_
  change _ = (((l.factorial : ℝ)⁻¹ • wave m w i θ ^ l).trace).re
  rw [trace_smul, Complex.smul_re, smul_eq_mul, wave, ordered_pow, trace_sum, Complex.re_sum,
    Finset.mul_sum, level]
  refine sum_congr rfl fun p _ => ?_
  rw [wave_product, angle_chain, trace_smul, trace_smul, trace_realMap,
    smul_eq_mul, smul_eq_mul, Complex.re_ofReal_mul, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, sub_zero, phase_re, wt, List.length_ofFn, mul_one, oscillation]
  ring

theorem value_zero (m : ℕ) (w : Arc n → ℝ) (i : Bool) :
    value m w i 0 = (exp (gen m n w)).trace := by
  refine (value_sum m w i 0).unique ?_
  simpa only [mul_one, oscillation, zero_mul, Real.cos_zero] using level_sum w (1 : Op m n)

def deficit (m : ℕ) (w : Arc n → ℝ) (i : Bool) :=
  value m w i 0 - value m w i (Real.pi/2)

def deficitWord (m : ℕ) (w : Arc n → ℝ) (i : Bool) (u : List (Arc n)) :=
  wt w (1 : Op m n) u * (1 - oscillation i (Real.pi / 2) u)

theorem deficit_sum (m : ℕ) (w : Arc n → ℝ) (i : Bool) :
    HasSum (fun l => level l (deficitWord m w i)) (deficit m w i) := by
  refine ((value_sum m w i 0).sub (value_sum m w i (Real.pi/2))).congr_fun fun l => ?_
  simp only [level, deficitWord, mul_sub, oscillation, zero_mul, Real.cos_zero, mul_one,
    sum_sub_distrib]

theorem deficitWord_nn (m : ℕ) (hw : ∀ a, 0 ≤ w a) (i : Bool) (u : List (Arc n)) :
    0 ≤ deficitWord m w i u :=
  mul_nonneg (wt_nn hw positive_one u) (sub_nonneg.mpr (Real.cos_le_one _))

theorem deficit_nn (m : ℕ) (hw : ∀ a, 0 ≤ w a) (i : Bool) : 0 ≤ deficit m w i :=
  HasSum.nonneg (level_nn (deficitWord_nn m hw i)) (deficit_sum m w i)

theorem factor_mono (hv : ∀ a, 0 ≤ v a) (h : ∀ a, v a ≤ w a) (u : List (Arc n)) :
    factor v u ≤ factor w u := by
  induction u with
  | nil => exact le_rfl
  | cons a u ih => exact mul_le_mul (h a) ih (factor_nn hv u) ((hv a).trans (h a))

theorem wt_mono {B : Op m n} (hb : PositiveEntries B)
    (hv : ∀ a, 0 ≤ v a) (h : ∀ a, v a ≤ w a) (u : List (Arc n)) :
    wt v B u ≤ wt w B u :=
  mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (factor_mono hv h u) ((chain_nn m u).mul hb).trace)
    (inv_nonneg.mpr (Nat.cast_nonneg _))

theorem deficit_mono (m : ℕ) (hv : ∀ a, 0 ≤ v a) (h : ∀ a, v a ≤ w a) (i : Bool) :
    deficit m v i ≤ deficit m w i := by
  refine hasSum_le (fun l => level_mono (fun u => ?_) l) (deficit_sum m v i) (deficit_sum m w i)
  exact mul_le_mul_of_nonneg_right (wt_mono positive_one hv h u)
    (sub_nonneg.mpr (Real.cos_le_one _))

theorem deficit_const {J β : ℝ} (hJ : 0 ≤ J) (hβ : 0 ≤ β) (m n : ℕ) (i : Bool) :
    deficit m (fun _ : Arc n => β*J) i = D m n J β i * Z m n J β := by
  rw [deficit, value_const, value_const, zero_angle, D, sub_mul, one_mul,
    div_mul_cancel₀ _ (Z_pos hJ hβ m n).ne']

end QXY
