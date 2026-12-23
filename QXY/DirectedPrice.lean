module

public import QXY.LayerRates
public import QXY.PriceNumbers
public import QXY.WordLoss
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Pay for excess directed traffic and a large single-arc correction at either orientation. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Weave

open QXY.Ray QXY.Rough QXY.Mark QXY.Polar QXY.Cascade QXY.Mosaic

variable {m n d : ℕ} {σ τ : State m n} {x : Site n} {a : Arc n} {b : Bool}
variable {s t : Frame n d} {u : Event (TypeArc n)} {E A : Finset (Moment n)} {j k l : ℕ}
variable {w : List (Arc n)} {c : ℝ}

open Real

theorem half_price (hm : Size m) (hi : Interior σ τ x) (hc : 999*duration m ≤ c)
    (h : available σ τ x < (directed x b w:ℝ)+64) :
    16 ≤ Polar.spent (duration m) c x (rateOn (half x b) (39/100)) true σ τ w := by
  rw [Polar.spent,ite_eq_left rfl,rate_cost,clock_size,rate_sum,half_card,← directed]
  push_cast
  unfold available at h
  linarith only [h,hm.lower,exp_half_rate,hi.reach_bound hc (39/100)]

theorem traffic_price (hm : Size m) (hi : Interior σ τ x) (hc : 999*duration m ≤ c)
    (h : available σ τ x < (directed x b w:ℝ)+4*Ray.frequency a w) :
    16 ≤ Polar.spent (duration m) c x (rateOn (half x b) (1/4) + rateOn {a} 1) true σ τ w := by
  refine le_trans ?_ (layer_bound _ _ (by norm_num) (by norm_num))
  rw [← directed,sum_singleton,card_singleton,half_card,show (1:ℝ)/4+1 = 5/4 by norm_num]
  push_cast
  unfold available at h
  linarith only [h,hm.lower,exp_five,exp_quarter,hi.reach_bound hc (1/4)]

end QXY.Weave
