module

public import QXY.Oscillator
public import QXY.TwoMeters
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Folding each half-line towards the well centre gives a temperature-independent partition ratio. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Bose

open Matrix NormedSpace QXY.Mark

variable {m n ν : ℕ} {b : ℝ}

def scalarZ (m ν : ℕ) (b : ℝ) :=
  ∑ j : Digit m, Real.exp (-b * ((j.val:ℝ)-ν)^2)

theorem scalarZ_pos (m ν : ℕ) (b : ℝ) : 0 < scalarZ m ν b :=
  sum_pos (fun _ _ => Real.exp_pos _) univ_nonempty

def fold (h : ν ≤ m+1) (j : Digit m) : Digit m :=
  ⟨if j.val ≤ ν then (ν+j.val+1)/2 else (ν+j.val)/2,by
    have := j.isLt
    split <;> omega⟩

theorem fold_bound (h : ν ≤ m+1) (j : Digit m) :
    2 * (((fold h j).val:ℝ)-ν)^2 ≤ ((j.val:ℝ)-ν)^2 := by
  by_cases e : j.val ≤ ν
  · have he : (fold h j).val ≤ ν := by simp only [fold,e,ite_true]; omega
    have hg : ν + j.val ≤ 2 * (fold h j).val := by simp only [fold,e,ite_true]; omega
    have h₁ : ((fold h j).val:ℝ) ≤ ν := by exact_mod_cast he
    have h₂ : (ν:ℝ) + j.val ≤ 2 * (fold h j).val := by exact_mod_cast hg
    nlinarith [pow_le_pow_left₀ (by linarith : 0 ≤ 2*((ν:ℝ)-(fold h j).val))
      (by linarith : 2*((ν:ℝ)-(fold h j).val) ≤ (ν:ℝ)-j.val) 2]
  · have he : ν ≤ (fold h j).val := by simp only [fold,e,ite_false]; omega
    have hg : 2 * (fold h j).val ≤ ν + j.val := by simp only [fold,e,ite_false]; omega
    have h₁ : (ν:ℝ) ≤ (fold h j).val := by exact_mod_cast he
    have h₂ : 2 * ((fold h j).val:ℝ) ≤ ν + j.val := by exact_mod_cast hg
    nlinarith [pow_le_pow_left₀ (by linarith : 0 ≤ 2*(((fold h j).val:ℝ)-ν))
      (by linarith : 2*(((fold h j).val:ℝ)-ν) ≤ (j.val:ℝ)-ν) 2]

theorem scalarZ_ratio (h : ν ≤ m+1) (hb : 0 ≤ b) :
    scalarZ m ν (b/2) ≤ 4 * scalarZ m ν b := by
  let f (j : Digit m) : Digit m × Fin 4 := (fold h j,⟨j.val % 4,by omega⟩)
  have hinj : Function.Injective f := by
    intro i j e
    have e₁ := congrArg (fun p => (p : Digit m × Fin 4).1.val) e
    have e₂ := congrArg (fun p => (p : Digit m × Fin 4).2.val) e
    simp only [f,fold] at e₁ e₂
    exact Fin.ext (by split_ifs at e₁ <;> omega)
  let g (p : Digit m × Fin 4) := Real.exp (-b * ((p.1.val:ℝ)-ν)^2)
  have he : (∑ p, g p) = 4 * scalarZ m ν b := by
    rw [Fintype.sum_prod_type,scalarZ,Finset.mul_sum]
    exact sum_congr rfl fun i _ => by simp [g]
  rw [← he]
  refine le_trans (b := ∑ j, g (f j)) (sum_le_sum fun j _ => ?_) ?_
  · apply Real.exp_le_exp.mpr
    change _ ≤ -b * (((fold h j).val:ℝ)-ν)^2
    nlinarith [mul_le_mul_of_nonneg_left (fold_bound h j) hb]
  rw [← sum_image hinj.injOn]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => (Real.exp_pos _).le

theorem well_price (m ν : ℕ) (x : Site n) (b : ℝ) :
    (exp ((-b) • well m ν x)).trace =
      ∏ y : Site n, if y = x then scalarZ m ν b else (m+2:ℝ) := by
  rw [well,diagonal_scaled,trace]
  let f (y : Site n) (j : Digit m) := if y = x then Real.exp (-b * ((j.val:ℝ)-ν)^2) else 1
  have he : (fun y => if y = x then scalarZ m ν b else (m+2:ℝ)) = fun y => ∑ j, f y j := by
    funext y
    by_cases hy : y = x <;> simp [f,hy,scalarZ,Digit]
  rw [he,Fintype.prod_sum]
  refine sum_congr rfl fun σ _ => ?_
  simp [diag_apply,f]

end QXY.Bose
