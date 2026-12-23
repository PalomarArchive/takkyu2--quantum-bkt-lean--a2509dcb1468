module

public import QXY.Charge
public import QXY.Perturb
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Real gauge transform

Wordwise charge conservation gives the exact insertion factor. The symmetric
part of the transformed generator has undirected couplings proportional to cosh.
-/

@[expose] public section
noncomputable section

open Classical Finset Matrix NormedSpace

namespace QXY

variable {m n : ℕ} {J β : ℝ}

theorem gradient_rev (f : Site n → ℝ) (a : Arc n) :
    gradient f (rev a) = -gradient f a := by
  rw [gradient, src_rev, dst_rev, gradient, neg_sub]

def tilted (c : ℝ) (f : Site n → ℝ) (a : Arc n) := c * Real.exp (gradient f a)
def evenPart (c : ℝ) (f : Site n → ℝ) (a : Arc n) := c * Real.cosh (gradient f a)

theorem tilted_factor (c : ℝ) (f : Site n → ℝ) (u : List (Arc n)) :
    factor (tilted c f) u = factor (fun _ => c) u * Real.exp (transfer f u) := by
  induction u with
  | nil => simp [factor, transfer]
  | cons a u ih =>
    rw [show factor (tilted c f) (a::u) = tilted c f a * factor (tilted c f) u from rfl,
      show factor (fun _ => c) (a::u) = c * factor (fun _ => c) u from rfl,
      show transfer f (a::u) = gradient f a + transfer f u from rfl, ih, tilted, Real.exp_add]
    ring

theorem tilted_insert_word (m : ℕ) (c : ℝ) (f : Site n → ℝ) (x : Site n) (u : List (Arc n)) :
    wt (tilted c f) (pair m 0 x) u = bare c (pair m 0 x) u * Real.exp (f x - f 0) := by
  rw [bare, wt, wt, tilted_factor]
  by_cases h : (chain m u * pair m 0 x).trace = 0
  · simp only [h, mul_zero, zero_mul]
  rw [pair_transfer f h]
  ring

theorem tilted_insert (m : ℕ) (J β : ℝ) (f : Site n → ℝ) (x : Site n) :
    (exp (gen m n (tilted (β * J) f)) * pair m 0 x).trace =
      (heat m n J β * pair m 0 x).trace * Real.exp (f x - f 0) := by
  refine (level_sum _ _).unique ?_
  refine ((bare_sum J β (pair m 0 x)).mul_right (Real.exp (f x - f 0))).congr_fun fun l => ?_
  simp only [level, Finset.sum_mul, tilted_insert_word]

theorem symm_tilted (m : ℕ) (c : ℝ) (f : Site n → ℝ) :
    symmPart (gen m n (tilted c f)) = gen m n (evenPart c f) := by
  rw [symmPart, gen_transpose, gen_scale, gen_scale, ← gen_add]
  apply congrArg (gen m n)
  funext a
  rw [tilted, tilted, evenPart, gradient_rev, Real.cosh_eq]
  ring

theorem cosh_loss {x : ℝ} (h : |x| ≤ 1) : Real.cosh x - 1 ≤ x ^ 2 := by
  have h₁ : |x ^ 2 / 2| ≤ 1 := by
    rw [abs_of_nonneg (by positivity)]
    nlinarith [sq_abs x, pow_le_pow_left₀ (abs_nonneg x) h 2]
  refine (sub_le_sub_right (Real.cosh_le_exp_half_sq x) 1).trans ?_
  have e := (le_abs_self _).trans (Real.abs_exp_sub_one_le h₁)
  rw [abs_of_nonneg (by positivity : 0 ≤ x ^ 2 / 2)] at e
  linarith

def energy (f : Site n → ℝ) := ∑ a : Arc n, gradient f a ^ 2

theorem evenPart_bound {c : ℝ} (hc : 0 ≤ c) {f : Site n → ℝ}
    (hf : ∀ a, |gradient f a| ≤ 1) :
    ∑ a : Arc n, (evenPart c f a - c) ≤ c * energy f := by
  rw [energy, Finset.mul_sum]
  refine sum_le_sum fun a _ => ?_
  rw [evenPart, ← mul_sub_one]
  exact mul_le_mul_of_nonneg_left (cosh_loss (hf a)) hc

theorem gauge_upper (hJ : 0 ≤ J) (hβ : 0 ≤ β) (m : ℕ) (x : Site n) (f : Site n → ℝ)
    (hf : ∀ a, |gradient f a| ≤ 1) :
    G m J β x ≤ cap m ^ 2 *
      Real.exp (β * J * energy f * cap m ^ 2 - (f x - f 0)) := by
  have hc := mul_nonneg hβ hJ
  have hz := Z_pos hJ hβ m n
  have h := insertion (pair_bound m 0 x) (sq_nonneg _) (gen m n (tilted (β*J) f))
  rw [tilted_insert, symm_tilted] at h
  have h₁ (a : Arc n) : β*J ≤ evenPart (β*J) f a :=
    le_mul_of_one_le_right hc (Real.one_le_cosh _)
  have h₂ (a : Arc n) : evenPart (β*J) f (rev a) = evenPart (β*J) f a := by
    rw [evenPart, evenPart, gradient_rev, Real.cosh_neg]
  rw [G, Real.exp_sub, ← mul_div_assoc, div_le_div_iff₀ hz (Real.exp_pos _)]
  refine h.trans ?_
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  refine (gen_cost m n J β h₁ h₂).trans ?_
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (evenPart_bound hc hf) (sq_nonneg _))) hz.le

end QXY
