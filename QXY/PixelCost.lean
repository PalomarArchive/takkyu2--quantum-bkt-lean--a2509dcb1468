module

public import QXY.CompleteSquare
public import QXY.Amplification
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Explicit tilted costs for unit, double and quadruple shifts at intensity three. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Pulse

open Real

abbrev Trio := table.Labels
def prism : Pixel Trio := table.mixture correct wide_live

theorem prism_weight (x : ℝ) : prism.weight x = table.curve x :=
  table.weight correct wide_live x

theorem prism_bounded : prism.Bounded (337/1000) :=
  table.bounded correct wide_live (by linarith [table_wide]) table_slim.2

theorem prism_cap {H c : ℝ} (hh : 0 < H) (hc : c ≤ 337/1000)
    (he : Real.exp (H^2*(1054/10000-c))+14/1000*Real.exp (H^2*(337/1000-c)) ≤ 1+14/1000) :
    prism.Controls H c := by
  intro x h ht
  rw [prism_weight,prism,table.moment,Sheet.curve]
  have he' := pow_le_pow_left₀ (abs_nonneg _) ht 2
  rw [sq_abs] at he'
  exact amp (by norm_num) (sq_nonneg _) he' (by positivity) table_wide.2 table_slim.2 hc
    (bellSum_nn ..) (bellSum_nn ..) (fraction x) he

theorem exp_fence {x a : ℝ} {k : ℕ} (hk : 0 < k) (hx : 0 ≤ x) (h : x < k)
    (hc : (1/(1-x/k))^k ≤ a) : Real.exp x ≤ a := by
  have hp : (0:ℝ) < k := by exact_mod_cast hk
  have he := Real.exp_bound_div_one_sub_of_interval (div_nonneg hx hp.le)
    ((div_lt_one hp).mpr h)
  have hh := pow_le_pow_left₀ (Real.exp_pos _).le he k
  rw [← Real.exp_nat_mul,mul_div_cancel₀ _ hp.ne'] at hh
  exact hh.trans hc

theorem cap_aux {x y a b : ℝ} (hx : 1/a ≤ Real.exp (-x)) (ha : 0 < a)
    (hy : Real.exp y ≤ b) (h : a+14/1000*b ≤ 1+14/1000) :
    Real.exp x+14/1000*Real.exp y ≤ 1+14/1000 := by
  rw [Real.exp_neg,← one_div (Real.exp _)] at hx
  linarith only [le_of_one_div_le_one_div ha hx,hy,h]

theorem cap_four : prism.Controls 4 (133/1000) := by
  refine prism_cap (by norm_num) (by norm_num) ?_
  refine cap_aux (a:=644/1000) (b:=264/10)
    (exp_raise (k:=64) (by decide) (by norm_num) (by norm_num)) (by norm_num) ?_ (by norm_num)
  rw [show (4:ℝ)^2*(337/1000-133/1000)=↑(3:ℕ)*1+264/1000 by norm_num,Real.exp_add,Real.exp_nat_mul]
  refine (mul_le_mul (pow_le_pow_left₀ (Real.exp_pos _).le
      (show Real.exp 1 ≤ 2719/1000 by linarith [Real.exp_one_lt_d9]) _)
    (show Real.exp (264/1000) ≤ 1304/1000 by
      refine exp_fence (k:=64) (by decide) ?_ ?_ ?_ <;> norm_num)
    (Real.exp_pos _).le (by positivity)).trans (by norm_num)

theorem cap_two : prism.Controls 2 (111/1000) := by
  refine prism_cap (by norm_num) (by norm_num) ?_
  refine cap_aux (a:=9780/10000) (b:=24900/10000)
    (exp_raise (k:=64) (by decide) (by norm_num) (by norm_num)) (by norm_num) ?_ (by norm_num)
  refine exp_fence (k:=64) (by decide) ?_ ?_ ?_ <;> norm_num

theorem cap_one : prism.Controls 1 (110/1000) := by
  refine prism_cap (by norm_num) (by norm_num) ?_
  refine cap_aux (a:=9960/10000) (b:=12600/10000)
    (exp_raise (k:=64) (by decide) (by norm_num) (by norm_num)) (by norm_num) ?_ (by norm_num)
  refine exp_fence (k:=64) (by decide) ?_ ?_ ?_ <;> norm_num

end QXY.Pulse
