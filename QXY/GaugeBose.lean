module

public import QXY.Inserted
public import QXY.Routes
public import QXY.Power
public import QXY.FullTrace
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A real gauge transformation for the unbounded one-body observable. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Bose

open Matrix NormedSpace Filter Topology

variable {m n ν : ℕ} {β : ℝ}

theorem gauged_numerator (m ν : ℕ) (hb : 0 < β) (f : Site n → ℝ) (x : Site n) :
    (exp (liftBox m ν β (tilted β f)) * move m 0 x).trace =
      numerator m ν β x * Real.exp (f x - f 0) := by
  have hs := high_self m ν
  have hk := contribution_sum hs hb.le (standard_slots n)
    (show ∀ e, 0 ≤ tilted 1 f e from fun _ => mul_nonneg zero_le_one (Real.exp_pos _).le)
    (move_nn m 0 x)
  have he : (fun e => β * tilted 1 f e) = tilted β f := by
    funext e
    simp [tilted]
  rw [field_scale,he] at hk
  simp only [standard,mul_one] at hk
  refine hk.unique ?_
  have ht := standard_sum hs hb.le (move_nn m 0 x)
  refine (ht.mul_right (Real.exp (f x-f 0))).congr_fun fun p => ?_
  rw [tilted_factor,factor_const,one_pow,one_mul]
  by_cases hu : (run m ν (room m ν) (standard n) (script p) * move m 0 x).trace = 0
  · simp only [contribution] at hu ⊢
    rw [hu]; ring
  rw [hops,open_transfer f hu]

theorem tilted_even (β : ℝ) (f : Site n → ℝ) : evenWeight (tilted β f) = evenPart β f := by
  funext e
  rw [evenWeight,tilted,tilted,gradient_rev,evenPart,Real.cosh_eq]
  ring

theorem gauge_bound (h : ν ≤ m+1) (hb : 0 < β) (x : Site n) (f : Site n → ℝ)
    (hf : ∀ e, |gradient f e| ≤ 1) :
    equalTime m ν β x ≤ β⁻¹ * Real.exp
      ((β * energy f + β)*(16*scale ν β) - (f x-f 0)) := by
  have hz := partition_pos m n ν hb.le
  have h₁ : ∀ e, β ≤ evenWeight (tilted β f) e := by
    rw [tilted_even]
    exact fun _ => le_mul_of_one_le_right hb.le (Real.one_le_cosh _)
  have h₂ : ∀ e, evenWeight (tilted β f) e - β ≤ 10000*β := by
    rw [tilted_even]
    intro e
    have he : Real.cosh (gradient f e) - 1 ≤ 1 :=
      (cosh_loss (hf e)).trans (by
        rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) (hf e))
    rw [evenPart]
    linarith [mul_le_mul_of_nonneg_left he hb.le]
  have hh := test_bill (w:=tilted β f) h hb (test_move m 0 x hb)
    (fun e => mul_nonneg hb.le (Real.exp_pos _).le) h₁ h₂
  rw [gauged_numerator m ν hb f x] at hh
  have hu : (∑ e, rise β (tilted β f) e) ≤ β * energy f := by
    simp only [rise,tilted_even]
    exact evenPart_bound hb.le hf
  rw [equalTime,Real.exp_sub,← mul_div_assoc,div_le_div_iff₀ hz (Real.exp_pos _),mul_assoc]
  refine hh.trans ?_
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (add_le_add hu le_rfl)
      (mul_nonneg (by norm_num) (scale_pos ν β).le))) hz.le) (inv_nonneg.mpr hb.le)

end QXY.Bose
