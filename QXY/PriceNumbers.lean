module

public import QXY.FilmPrice
public import QXY.HalfBill
public import QXY.PayoutFee
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Small exponential estimates for pricing the local tests. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Weave

open QXY.Ray QXY.Rough QXY.Mark QXY.Polar QXY.Cascade QXY.Mosaic

open Real

theorem exp_quarter : exp (1/4) ≤ 1285/1000 :=
  Mark.Field.exp_fence (k:=64) (by decide) (by norm_num) (by norm_num) (by norm_num)

theorem exp_five : exp (5/4) ≤ 352/100 :=
  Mark.Field.exp_fence (k:=128) (by decide) (by norm_num) (by norm_num) (by norm_num)

theorem exp_half_rate : exp (39/100) ≤ 148/100 :=
  Mark.Field.exp_fence (k:=64) (by decide) (by norm_num) (by norm_num) (by norm_num)

theorem gain_limits : 1/4 ≤ Book.gain ∧ Book.gain ≤ 33/100 := by
  rw [Book.gain,le_log_iff_exp_le (by norm_num),log_le_iff_le_exp (by norm_num)]
  refine ⟨by linarith only [exp_quarter],?_⟩
  have he := Mosaic.exp_upper 33 100 100 139 (by decide) (by decide)
    (x:=-(33/100)) (by norm_num) (by decide +kernel)
  rw [exp_neg,inv_eq_one_div] at he
  norm_num at he
  rw [inv_eq_one_div,div_le_div_iff₀ (exp_pos _) (by norm_num)] at he
  linarith

theorem ratio_price : exp (1342/100)/10^13 ≤ 1/8000000 := by
  have he : exp 14 ≤ (2719/1000:ℝ)^14 := by
    rw [show (14:ℝ) = (14:ℕ)*1 by norm_num,exp_nat_mul]
    exact pow_le_pow_left₀ (exp_pos _).le (by linarith [exp_one_lt_d9]) _
  linarith only [(exp_le_exp.mpr (by norm_num : (1342:ℝ)/100 ≤ 14)).trans he]

theorem panel_price : exp (-(1086/100)) ≤ 2/100000 := by
  have h := Mosaic.exp_upper 1086 100 2 100000 (by decide) (by decide)
    (x:=-(1086/100)) (by norm_num) (by decide +kernel)
  exact_mod_cast h

theorem escape_price : exp (-14) ≤ 1/1000000 := by
  have h := Mosaic.exp_upper 14 1 1 1000000 (by decide) (by decide)
    (x:=-14) (by norm_num) (by decide +kernel)
  exact_mod_cast h

theorem shared_price : exp (-16) ≤ 1/8000000 := by
  have h := Mosaic.exp_upper 16 1 1 8000000 (by decide) (by decide)
    (x:=-16) (by norm_num) (by decide +kernel)
  exact_mod_cast h

end QXY.Weave
