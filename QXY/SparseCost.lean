module

public import QXY.RiskLedger
public import QXY.OrdinaryPrice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The exact word law has the required sparse joint probabilities. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Weave

open QXY.Ray QXY.Rough QXY.Mark QXY.Polar QXY.Cascade QXY.Mosaic

variable {m n d : ℕ} {σ τ : State m n} {x : Site n} {a : Arc n} {b : Bool}
variable {s t : Frame n d} {u : Event (TypeArc n)} {E A : Finset (Moment n)} {j k l : ℕ}
variable {w : List (Arc n)} {c : ℝ}

open Real

theorem price_normal (hm : Size m) (hi : Interior σ τ x) (hc : 999*duration m ≤ c) :
    deficit σ τ x w ≤ (tariff n).ledger σ τ (duration m) c w x := by
  change _ ≤ ∑ t : Key x, line σ τ c w x t
  rw [Fintype.sum_option,Fintype.sum_option,Fintype.sum_sum_type,deficit,fees,add_left_comm]
  refine add_le_add ?_ (add_le_add (word_fee hm hi hc) ?_)
  · change 4/50000000 ≤ 4/50000000 * exp (Polar.spent (duration m) c x (fun _ => 0) false σ τ w)
    simp [Polar.spent,readingCost,overhead]
  rw [← sum_coe_sort (near x) (fun a => charge (Ray.frequency a w))]
  exact le_trans (sum_le_sum (fun a _ => ratio_fee σ τ c x w a.val))
    (le_add_of_nonneg_right (sum_nonneg fun _ _ => line_nn ..))

theorem price_adequate (hm : Size m) (hc : 999*duration m ≤ c)
    (σ τ : State m n) (w : List (Arc n)) (x : Site n) :
    (cost m n).value σ τ w x ≤ (tariff n).ledger σ τ (duration m) c w x := by
  change (if Stable σ τ x w then min 1 (deficit σ τ x w) else 1) ≤ _
  split
  next h => exact (min_le_right ..).trans (price_normal hm h.1 hc)
  next h => exact price_failure hm hc h

theorem sparse_cost (hm : Size m) (hc : 999*duration m ≤ c)
    (ht : Polar.Normal m n (duration m+c)) {S : Finset (Site n)} (hs : Sparse S) :
    (cost m n).joint (duration m) c S ≤ ceiling^S.card * part m n (duration m+c) :=
  (tariff n).joint (cost m n) (price_adequate hm hc) (duration_pos _)
    (by linarith [duration_pos m]) ht total_cost hs

end QXY.Weave
