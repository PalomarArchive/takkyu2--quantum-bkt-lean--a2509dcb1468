module

public import QXY.LogCenter
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Signed moment bounds on the third and higher terms of a local logarithm. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Polar

open QXY.Mark QXY.Ray
variable {I : Type} {S T A B : Finset I} {i j k : I} {F : Mark.Field I}
variable {a b c x y z R D W : ℝ} {f g w : Finset I → ℝ}


def excessSlope (c R : ℝ) := riseRate (c+R) - riseRate c - curvature c * R

def higher (c x : ℝ) :=
  logAmp c-logAmp (c+x) - riseRate c*x - curvature c*x^2/2

theorem higher_series (h : |c|+|x| < 1) :
    HasSum (fun k : ℕ => termCoeff c (k+2)*x^(k+2+1)/(((k+2:ℕ):ℝ)+1)) (higher c x) := by
  have hh := (hasSum_nat_add_iff' 2).mpr (log_series h)
  convert hh using 1
  simp only [sum_range_succ,sum_range_zero,higher,riseRate,curvature]
  push_cast
  ring

theorem excess_series (h : |c|+|x| < 1) :
    HasSum (fun k : ℕ => termCoeff c (k+2)*x^(k+2)) (excessSlope c x) := by
  have hh := (hasSum_nat_add_iff' 2).mpr (tangent_series h)
  convert hh using 1
  simp only [sum_range_succ,sum_range_zero,excessSlope,riseRate,curvature]
  ring

theorem excess_nn (hR : 0 ≤ R) (h : |c|+R < 1) : 0 ≤ excessSlope |c| R := by
  have hh := excess_series (c:=|c|) (x:=R) (by rwa [abs_abs,abs_of_nonneg hR])
  exact hasSum_le (fun _ => mul_nonneg (coeff_pos (abs_nonneg _) (by linarith) _)
    (pow_nonneg hR _)) (hasSum_zero (β:=ℕ)) hh

theorem expense_higher (hy : 1 ≤ y) (hr : |c|+R < 1)
    (hf : Expense S y f R) :
    Expense S y (fun A => higher c (f A)) (excessSlope |c| R * (R/3)) := by
  have hp := hf.nn
  have ht := excess_series (c:=|c|) (x:=R) (by rwa [abs_abs,abs_of_nonneg hp])
  refine expense_series (fun k A =>
    termCoeff c (k+2)*f A^(k+2+1)/(((k+2:ℕ):ℝ)+1)) _ (fun k => ?_)
      (fun A hA => higher_series (by linarith [hf.eval hy hA])) (ht.mul_right (R/3))
  have h := (hf.pow (k+2+1)).scale (termCoeff c (k+2)/(((k+2:ℕ):ℝ)+1))
  rw [abs_div,coeff_abs (by linarith),abs_of_pos (by positivity : 0 < ((k+2:ℕ):ℝ)+1)] at h
  refine (h.up (by linarith) ?_).congr fun A _ => by ring
  rw [pow_succ _ (k+2),div_mul_eq_mul_div,← mul_div_assoc,← mul_assoc]
  refine div_le_div_of_nonneg_left ?_ (by norm_num) (by push_cast; linarith [(Nat.cast_nonneg (α:=ℝ) k)])
  exact mul_nonneg (mul_nonneg (coeff_pos (abs_nonneg _) (by linarith) _) (pow_nonneg hp _)) hp

theorem expense_increment (hy : 1 ≤ y) (hr : |c|+R < 1)
    (hf : Expense S y f R) (hg : Expense S y g R) (hd : Expense S y (fun A => f A - g A) D) :
    Expense S y (fun A => higher c (f A) - higher c (g A)) (excessSlope |c| R * D) := by
  have hp := hf.nn
  have ht := excess_series (c:=|c|) (x:=R) (by rwa [abs_abs,abs_of_nonneg hp])
  refine expense_series (fun k A =>
    termCoeff c (k+2)*f A^(k+2+1)/(((k+2:ℕ):ℝ)+1) -
    termCoeff c (k+2)*g A^(k+2+1)/(((k+2:ℕ):ℝ)+1)) _ (fun k => ?_)
      (fun A hA => (higher_series (by linarith [hf.eval hy hA])).sub
        (higher_series (by linarith [hg.eval hy hA]))) (ht.mul_right D)
  have h := (expense_pow_diff hf hg hd (k+2)).scale (termCoeff c (k+2)/(((k+2:ℕ):ℝ)+1))
  rw [abs_div,coeff_abs (by linarith),abs_of_pos (by positivity : 0 < ((k+2:ℕ):ℝ)+1)] at h
  refine (h.up (by linarith) ?_).congr fun A _ => by ring
  exact le_of_eq (by field_simp)

end QXY.Polar
