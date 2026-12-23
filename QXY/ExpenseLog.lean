module

public import QXY.ExpenseSeries
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A uniform insertion cost for the logarithm of the spin amplitude. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Mark

open QXY.Ray

variable {I : Type} {S : Finset I} {a b y M : ℝ} {h f g : Finset I → ℝ}

variable {R D : ℝ}

theorem expense_pow_diff (hf : Expense S y f R) (hg : Expense S y g R)
    (hd : Expense S y (fun A => f A-g A) D) (k : ℕ) :
    Expense S y (fun A => f A^(k+1)-g A^(k+1)) (((k:ℝ)+1)*R^k*D) := by
  induction k with
  | zero => simpa using hd
  | succ k ih =>
    have he := (hf.mul ih).add (hd.mul (hg.pow (k+1)))
    rw [show R*(((k:ℝ)+1)*R^k*D) + D*R^(k+1) = (((↑(k+1):ℝ))+1)*R^(k+1)*D by
      push_cast; ring] at he
    exact he.congr fun A _ => by ring

def logAmp (u : ℝ) := Real.log (1-u^2) / 2

theorem expense_log_diff (hy : 1 ≤ y) (hr : R < 1)
    (hf : Expense S y f R) (hg : Expense S y g R)
    (hd : Expense S y (fun A => f A-g A) D) :
    Expense S y (fun A => logAmp (f A)-logAmp (g A)) (R*D*(1-R^2)⁻¹) := by
  have hh := hf.nn
  have hr' : R^2 < 1 := by nlinarith
  let F := fun (p : Finset I → ℝ) (k : ℕ) (A : Finset I) => (p A^2)^(k+1)/((k:ℝ)+1)
  refine expense_series (fun k A => (-1/2)*(F f k A-F g k A)) _
    (fun k => ?_) (fun A hA => ?_) ((hasSum_geometric_of_lt_one (sq_nonneg R) hr').mul_left (R*D))
  · have ht := ((hd.mul hf).add (hd.mul hg)).congr (g := fun A => f A^2-g A^2)
      (fun A _ => by ring)
    have he := (expense_pow_diff (hf.pow 2) (hg.pow 2) ht k).scale ((-1/2)/((k:ℝ)+1))
    rw [abs_div,abs_of_pos (show (0:ℝ) < k+1 by positivity),
      show |(-1:ℝ)/2| = 1/2 by norm_num,show 1/2/((k:ℝ)+1)*
        ((k+1:ℝ)*(R^2)^k*(D*R+D*R)) = R*D*(R^2)^k by field_simp; ring] at he
    exact he.congr fun A _ => by unfold F; ring
  have hx {p : Finset I → ℝ} (hp : Expense S y p R) :
      HasSum (fun k => F p k A) (-Real.log (1-p A^2)) := by
    apply Real.hasSum_pow_div_log_of_abs_lt_one
    rw [abs_of_nonneg (sq_nonneg _)]
    exact (sq_le_sq.mpr ((hp.eval hy hA).trans (le_abs_self _))).trans_lt hr'
  convert ((hx hf).sub (hx hg)).mul_left (-1/2) using 1
  unfold logAmp
  ring

theorem expense_log (hy : 1 ≤ y) (hr : R < 1)
    (hf : Expense S y f R) :
    Expense S y (fun A => logAmp (f A)) (R^2/2*(1-R^2)⁻¹) := by
  have hr' : R^2 < 1 := by nlinarith [hf.nn]
  refine expense_series (fun k A => (-1/2)*((f A^2)^(k+1)/((k:ℝ)+1))) _
    (fun k => ?_) (fun A hA => ?_) ((hasSum_geometric_of_lt_one (sq_nonneg R) hr').mul_left (R^2/2))
  · have he := ((hf.pow 2).pow (k+1)).scale ((-1/2)/((k:ℝ)+1))
    rw [abs_div,abs_of_pos (show (0:ℝ) < k+1 by positivity),
      show |(-1:ℝ)/2| = 1/2 by norm_num] at he
    refine (he.up (by linarith) ?_).congr fun A _ => by ring
    rw [pow_succ]
    exact (mul_le_mul_of_nonneg_right
      (div_le_self (by norm_num : (0:ℝ) ≤ 1/2) (by simp : (1:ℝ) ≤ k+1)) (by positivity)).trans_eq
      (by ring)
  have hu : |f A^2| < 1 := by
    rw [abs_of_nonneg (sq_nonneg _)]
    exact (sq_le_sq.mpr ((hf.eval hy hA).trans (le_abs_self _))).trans_lt hr'
  convert (Real.hasSum_pow_div_log_of_abs_lt_one hu).mul_left (-1/2) using 1
  unfold logAmp
  ring

end QXY.Mark
