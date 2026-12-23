module

public import QXY.LayerRates
public import QXY.WordLoss
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Account for ordinary panel losses and the relative error in the clear bond rates. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Weave

open QXY.Ray QXY.Rough QXY.Mark QXY.Polar QXY.Cascade QXY.Mosaic

variable {m n d : ℕ} {σ τ : State m n} {x : Site n} {a : Arc n} {b : Bool}
variable {s t : Frame n d} {u : Event (TypeArc n)} {E A : Finset (Moment n)} {j k l : ℕ}
variable {w : List (Arc n)} {c : ℝ}

open Real

theorem word_fee (hm : Size m) (hi : Interior σ τ x) (hc : 999*duration m ≤ c) :
    (program σ τ x).fee (localCount x w) ≤ exp (-(1086/100)) *
      exp (Polar.spent (duration m) c x (rateOn (near x) Book.gain) true σ τ w) := by
  have he : ((near x).card:ℝ) ≤ 8 := by exact_mod_cast near_card x
  rw [Book.fee,Book.tax,← exp_add,exp_le_exp,Polar.spent,rate_sum,← localCount,
    ite_eq_left rfl,clock_size,rate_cost,Book.gain,exp_log (by norm_num)]
  linarith only [he,hi.measured hm hc]

theorem ratio_fee (σ τ : State m n) (c : ℝ) (x : Site n) (w : List (Arc n)) (a : Arc n) :
    charge (Ray.frequency a w) ≤ exp (1342/100)/10^13 *
      exp (Polar.spent (duration m) c x (rateOn {a} (log (16/5))) false σ τ w) := by
  rw [Polar.spent,rate_sum,sum_singleton,clock_size,rate_cost,card_singleton,Nat.cast_one,
    ite_eq_right (by decide : false ≠ true),add_zero,exp_log (by norm_num),
    div_mul_eq_mul_div,← exp_add,show 1342/100 + (log (16/5)*↑(Ray.frequency a w) -
      61/10 * (1 * (16/5 - 1))) = Ray.frequency a w * log (16/5) by ring,
    exp_nat_mul,exp_log (by norm_num),charge]
  exact le_of_eq (by ring)

end QXY.Weave
