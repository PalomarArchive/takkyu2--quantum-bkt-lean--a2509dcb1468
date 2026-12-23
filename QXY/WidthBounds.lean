module

public import QXY.Distant
public import QXY.ReadCurve
public import QXY.RatesThree
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Coarse rational enclosures of the two logarithmic widths. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Pulse

open QXY.Rough Real

theorem exp_raise {x a : ℝ} {k : ℕ} (hk : 0 < k) (hx : 0 ≤ x)
    (hc : a ≤ (x/k+1)^k) : a ≤ Real.exp x := by
  have hp : (0:ℝ) < k := by exact_mod_cast hk
  have hh := pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp (x/k)) k
  rw [← Real.exp_nat_mul,mul_div_cancel₀ _ hp.ne'] at hh
  exact hc.trans hh

theorem table_wide : 1/10 ≤ table.wide ∧ table.wide ≤ 1054/10000 := by
  have he := table.wide_exp correct
  change Real.exp (-table.wide) = ((9:ℕ):ℝ)/((10:ℕ):ℝ) at he
  norm_num at he
  constructor
  · linarith only [Real.add_one_le_exp (-table.wide),he]
  have hh : Real.exp table.wide = 10/9 := by
    rw [← neg_neg table.wide,Real.exp_neg,he]
    norm_num
  rw [← Real.exp_le_exp,hh]
  exact exp_raise (k:=160) (by decide) (by norm_num) (by norm_num)

theorem table_slim : 2/7 ≤ table.slim ∧ table.slim ≤ 337/1000 := by
  have he := table.slim_exp correct
  change Real.exp (-table.slim) = ((5:ℕ):ℝ)/((7:ℕ):ℝ) at he
  norm_num at he
  constructor
  · linarith only [Real.add_one_le_exp (-table.slim),he]
  have hh : Real.exp table.slim = 7/5 := by
    rw [← neg_neg table.slim,Real.exp_neg,he]
    norm_num
  rw [← Real.exp_le_exp,hh]
  exact exp_raise (k:=128) (by decide) (by norm_num) (by norm_num)

theorem within {l : List Node} {b : ℕ} (h : inside l b = true) :
    ∀ r ∈ l, radix ≤ r.1 ∧ r.1 ≤ radix*b ∧ 0 < r.2 := by
  simpa only [inside,List.all_eq_true,decide_eq_true_eq] using h

theorem wide_live : Live table.strong :=
  live_of (by decide) fun i hi => (within wide_range i hi).2.2

theorem slim_live : Live table.weak :=
  live_of (by decide) fun i hi => (within slim_range i hi).2.2

theorem slim_limit : Limited table.weak 12 := by
  refine limited_of (k:=100000) (fun i hi =>
    ⟨(within slim_range i hi).1,(within slim_range i hi).2.1⟩) ?_
  rw [show (12:ℝ) = ↑(12:ℕ)*1 by norm_num,Real.exp_nat_mul]
  exact le_trans (b := (27/10:ℝ)^12) (by norm_num)
    (pow_le_pow_left₀ (by norm_num) (exp_raise (k:=128) (by decide) (by norm_num) (by norm_num)) _)

end QXY.Pulse
