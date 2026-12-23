module

public import QXY.WidthBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A common majorant for the two consecutive ratios beyond count 48. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Pulse

open QXY.Rough Real
variable {j : ℕ} {l : List Node}

def envelope (j : ℕ) := (1300:ℝ)*(9/10)^(2*j+1)

theorem ratio {b : ℕ} (h : inside l b = true) (hb : 0 < b) (s : ℝ) (j : ℕ) :
    bellSum l s (j+1:ℕ) ≤ b*(Real.exp (-s))^(2*j+1)*bellSum l s j := by
  have hp : (0:ℝ) < b := by exact_mod_cast hb
  have hu : Limited l (Real.log b) :=
    limited_of (k:=b) (fun i hi => ⟨(within h i hi).1,(within h i hi).2.1⟩)
      (Real.exp_log hp).ge
  have hr := growth hu (j:ℝ) (by norm_num : (0:ℝ) ≤ 1)
  rw [mul_one,Real.exp_log hp] at hr
  rw [bellSum,bellSum,Nat.cast_add_one,← Real.exp_nat_mul]
  refine (mul_le_mul_of_nonneg_right hr (Real.exp_pos _).le).trans_eq ?_
  rw [mul_mul_mul_comm (b:ℝ),← Real.exp_add,mul_comm (b:ℝ)]
  push_cast
  ring_nf

theorem slim_ratio (hj : 48 ≤ j) : 100000*(5/7:ℝ)^(2*j+1) ≤ envelope j := by
  induction j, hj using Nat.le_induction with
  | base => norm_num [envelope]
  | succ j hj ih =>
    unfold envelope at *
    rw [show 2*(j+1)+1=2*j+1+2 by omega,pow_add _ (2*j+1) 2,pow_add _ (2*j+1) 2]
    linarith only [ih,show 0 ≤ (5/7:ℝ)^(2*j+1) by positivity]

theorem curve_ratio (hj : 48 ≤ j) :
    table.curve (j+1:ℕ) ≤ envelope j * table.curve j := by
  have hu := ratio wide_range (by decide) table.wide j
  have hv := ratio slim_range (by decide) table.slim j
  have ha : Real.exp (-table.wide) = 9/10 := by
    rw [table.wide_exp correct]
    change ((9:ℕ):ℝ)/((10:ℕ):ℝ) = _
    norm_num
  have hb : Real.exp (-table.slim) = 5/7 := by
    rw [table.slim_exp correct]
    change ((5:ℕ):ℝ)/((7:ℕ):ℝ) = _
    norm_num
  rw [ha,Nat.cast_ofNat] at hu
  rw [hb,Nat.cast_ofNat] at hv
  rw [Sheet.curve,Sheet.curve,mul_add]
  exact add_le_add hu (hv.trans (mul_le_mul_of_nonneg_right (slim_ratio hj) (bellSum_nn ..)))

end QXY.Pulse
