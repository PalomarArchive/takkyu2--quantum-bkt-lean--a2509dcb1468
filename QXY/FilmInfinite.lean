module

public import QXY.FilmFall
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! After 66, the cost of a single directed realization is dominated by the slope of the mixture. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Mosaic

open QXY.Ray QXY.Pulse Real

variable {a b c d k l n i j r s : ℕ} {x y z t h u v q : ℝ}

def rebate (j : ℕ) := -(1:ℝ)-2*siteBill (↑(j+1-26:ℕ))+2*siteBill (↑(j-26:ℕ))

theorem portion_step (hj : 66 ≤ j) :
    portionCap (j+1) = exp (rebate j)*portionCap j := by
  simp only [portionCap,timeShare,ite_eq_right (show ¬j+1 ≤ 26 by omega),
    ite_eq_right (show ¬j ≤ 26 by omega),ite_eq_right (show ¬j+1 ≤ 65 by omega),
    ite_eq_right (show ¬j ≤ 65 by omega),exposure,← exp_add,rebate,Nat.cast_add_one]
  congr 1; ring

theorem drift_bound (hj : 66 ≤ j) : ((j:ℝ)+1)*exp (drift j) ≤ speed * exp (rebate j) := by
  have hu : (66:ℝ) ≤ j := by exact_mod_cast hj
  have he : 4+4/100*((j:ℝ)-66) ≤ rebate j-drift j := by
    rw [rebate,drift,Nat.cast_sub (by omega),Nat.cast_sub (by omega)]
    unfold siteBill; push_cast
    linarith
  have hl : 50 ≤ exp 4 := by
    rw [show (4:ℝ)=↑(4:ℕ)*1 by norm_num,exp_nat_mul]
    exact (show (50:ℝ) ≤ (27/10:ℝ)^4 by norm_num).trans
      (pow_le_pow_left₀ (by norm_num) (by linarith [exp_one_gt_d9]) _)
  have hh := exp_le_exp.mpr he
  rw [exp_add,exp_sub] at hh
  rw [← le_div_iff₀ (exp_pos _),mul_div_assoc]
  have h₁ := (mul_le_mul hl (add_one_le_exp _) (by linarith) (exp_pos _).le).trans hh
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h₁ speed_pos.le)
  unfold speed; linarith

theorem directed_step (hj : 66 ≤ j) :
    exp (drift j)*(portionCap j*weighted j) ≤ portionCap (j+1)*weighted (j+1) := by
  have he : ((j:ℝ)+1)*weighted (j+1) = speed*weighted j := by
    rw [weighted,weighted,poisson,poisson,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add_one,pow_succ]
    field_simp
  rw [portion_step hj]
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < j+1 by positivity)
  rw [mul_left_comm ((j:ℝ)+1) (exp (rebate _)*_),he]
  linarith only [mul_le_mul_of_nonneg_right (drift_bound hj)
    (mul_pos (portionCap_pos j) (weighted_pos j)).le]

theorem single_term (hj : 26 ≤ j) : catalog.prefixSum j (cut j) = weighted j := by
  simp [Sheet.prefixSum,cut,Nat.sub_eq_zero_of_le hj,Sheet.term,clock_rate,weighted,poisson,speed]

theorem full_cap (j : ℕ) : basis j ≤ portionCap j * catalog.prefixSum j (cut j) := by
  rcases le_total j 66 with hh|hh
  · exact capped hh
  induction j,hh using Nat.le_induction with
  | base => exact capped le_rfl
  | succ j hj ih =>
    rw [single_term (by omega)] at ih ⊢
    exact (basis_descent hj).trans ((mul_le_mul_of_nonneg_left ih (exp_pos _).le).trans
      (directed_step hj))

end QXY.Mosaic
