module

public import QXY.FilmCounts
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The outermost slope and minimum width propagate the count estimate beyond the table. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Mosaic

open QXY.Ray QXY.Pulse Real

variable {a b c d k l n i j r s : ℕ} {x y z t h u v q : ℝ}

def clears (o : Dot) : Bool := decide (112000+o.d*o.p ≤ o.d*(1056+o.r))

theorem slope_check : painting.all clears = true := by decide +kernel

theorem tail_slope {o : Dot} (ho : o ∈ painting) :
    7 ≤ o.damp*(66-o.center) ∧ 12/100 ≤ o.damp := by
  have hx : 112000+o.d*o.p ≤ o.d*(1056+o.r) :=
    of_decide_eq_true (List.all_eq_true.mp slope_check o ho)
  have hh : (112000:ℝ)+o.d*o.p ≤ o.d*(1056+(o.r:ℝ)) := by exact_mod_cast hx
  have hv := (dots_good.paired.legal o ho).1
  have hu : (120:ℝ) ≤ o.d := by exact_mod_cast hv
  unfold Dot.damp Window.width Dot.center
  constructor <;> linarith

def drift (j : ℕ) := -(14:ℝ)-24/100*(j-66:ℝ)

theorem node_descent {o : Dot} (ho : o ∈ painting) (hj : 66 ≤ j) :
    o.light (j+1:ℝ) ≤ exp (drift j) * o.light j := by
  have hu : (66:ℝ) ≤ j := by exact_mod_cast hj
  have hh := tail_slope ho
  rw [Dot.light,Dot.light,mul_left_comm (exp _),← exp_add]
  refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) o.mass_nn
  unfold drift
  linarith only [hh.1,hh.2,mul_le_mul_of_nonneg_right hh.2 (sub_nonneg.mpr hu)]

theorem basis_descent (hj : 66 ≤ j) :
    basis ↑(j+1:ℕ) ≤ exp (drift j) * basis j := by
  rw [basis,basis,Pixel.weight,Pixel.weight,mul_sum]
  push_cast
  exact sum_le_sum fun i _ => node_descent (List.get_mem painting i) hj

end QXY.Mosaic
