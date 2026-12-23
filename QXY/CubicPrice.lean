module

public import QXY.MomentRebate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Keep the cubic contribution separate when summing all higher coefficients. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Cascade

open QXY.Mark QXY.Ray QXY.Polar

variable {I : Type} {S T A B : Finset I} {i j : I} {w f g e d : I → ℝ} {b : I → I → ℝ}
    {m l : ℕ} {x y z : ℝ}

variable {a c R : ℝ}

def fraction (m : ℕ) : ℝ := 16/25 + if m = 0 then 51/500 else 0

def remainderPrice (a R : ℝ) :=
  (16/25*excessSlope a R + (51/500)*(termCoeff a 2 * R^2))*R

theorem fraction_nn (m : ℕ) : 0 ≤ fraction m := by unfold fraction; split <;> norm_num

theorem fraction_le (m : ℕ) :
    tariff (m+2+1) ≤ ((↑(m+2):ℝ)+1)*fraction m := by
  rw [tariff,fraction]
  by_cases h : m = 0
  · subst m; norm_num
  rw [ite_eq_right h]
  push_cast
  have hg : (1:ℝ) ≤ m := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr h)
  linarith

theorem cubic_mono (hc : 0 ≤ c) (ha : c ≤ a) (hu : a < 1) :
    termCoeff c 2 ≤ termCoeff a 2 := by
  have h₁ : 0 < 1-a := by linarith
  have h₂ : 0 < 1+c := by linarith
  have he := pow_le_pow_left₀ (show 0 ≤ 1/(1-c) by
    exact div_nonneg zero_le_one (by linarith)) (one_div_le_one_div_of_le h₁
    (show 1-a ≤ 1-c by linarith)) 3
  have hf := pow_le_pow_left₀ (show 0 ≤ 1/(1+a) by
    exact div_nonneg zero_le_one (by linarith)) (one_div_le_one_div_of_le h₂
    (show 1+c ≤ 1+a by linarith)) 3
  simp only [termCoeff,show (2:ℕ)+1=3 by rfl,neg_div]
  linarith

theorem remainder_mono (hc : 0 ≤ c) (ha : c ≤ a) (hr : 0 ≤ R) (hu : a+R < 1) :
    remainderPrice c R ≤ remainderPrice a R :=
  mul_le_mul_of_nonneg_right (add_le_add (mul_le_mul_of_nonneg_left
    (excess_mono hc ha hr hu) (by norm_num)) (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (cubic_mono hc ha (by linarith)) (sq_nonneg _))
        (by norm_num))) hr

theorem price_series (hc : 0 ≤ c) (hr : 0 ≤ R) (hu : c+R < 1) :
    HasSum (fun k : ℕ => termCoeff c (k+2)*R^(k+2+1)*fraction k) (remainderPrice c R) := by
  have hh := excess_series (c:=c) (x:=R) (by rwa [abs_of_nonneg hc,abs_of_nonneg hr])
  have ht := hasSum_ite_eq (0:ℕ) (51/500*(termCoeff c 2 * R^2))
  refine (((hh.mul_left (16/25)).add ht).mul_right R).congr_fun fun k => ?_
  by_cases h : k = 0
  · subst k; norm_num [fraction]; ring
  simp only [fraction,ite_eq_right h,pow_succ _ (k+2)]
  ring

end QXY.Cascade
