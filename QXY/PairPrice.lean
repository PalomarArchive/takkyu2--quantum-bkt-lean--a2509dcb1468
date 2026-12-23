module

public import QXY.DirectedPrice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A pair in excess of the local allowance pays both orientations at once. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Weave

open QXY.Ray QXY.Rough QXY.Mark QXY.Polar QXY.Cascade QXY.Mosaic

variable {m n d : ℕ} {σ τ : State m n} {x : Site n} {a : Arc n} {b : Bool}
variable {s t : Frame n d} {u : Event (TypeArc n)} {E A : Finset (Moment n)} {j k l : ℕ}
variable {w : List (Arc n)} {c : ℝ}

open Real

theorem long_price (hm : Size m) (hi : Interior σ τ x) (hc : 999*duration m ≤ c) :
    48 ≤ 1/4 * ((program σ τ x).long+1:ℝ) + Polar.measuredPair (duration m) c σ τ x := by
  let R := program σ τ x
  have ht := trust σ τ x
  obtain ⟨_,hh⟩ := ht.prices
  have hz := R.fee_full hh (Nat.lt_succ_self R.short)
  rw [Book.fee,one_le_exp_iff,Book.tax,Nat.cast_add_one] at hz
  change 48 ≤ 1/4*((R.long:ℝ)+1) + _
  have he : R.long = R.short+104 := ht.scope
  rw [he,Nat.cast_add,Nat.cast_ofNat]
  have hv : R.lowReading ≤ Polar.measuredPair (duration m) c σ τ x := hi.measured hm hc
  linarith only [hv,low_floor R,hz,mul_le_mul_of_nonneg_right gain_limits.2
    (show 0 ≤ (R.short:ℝ)+1 by positivity)]

theorem pair_price (hm : Size m) (hi : Interior σ τ x) (hc : 999*duration m ≤ c)
    (h : (program σ τ x).long < localCount x w + 3*(Ray.frequency a w+Ray.frequency (rev a) w)) :
    16 ≤ Polar.spent (duration m) c x
      (rateOn (near x) (1/4) + rateOn {a,rev a} (3/4)) true σ τ w := by
  have ha : a ∉ ({rev a} : Finset (Arc n)) := by
    rcases a with ⟨e,b⟩
    cases b <;> simp [rev]
  refine le_trans ?_ (layer_bound _ _ (by norm_num) (by norm_num))
  rw [← localCount,sum_insert ha,sum_singleton,card_insert_of_notMem ha,card_singleton,
    show (1:ℝ)/4+3/4=1 by norm_num]
  push_cast
  have hh : ((program σ τ x).long:ℝ)+1 ≤
      localCount x w + 3*((Ray.frequency a w:ℝ)+Ray.frequency (rev a) w) := by exact_mod_cast h
  have he : ((near x).card:ℝ) ≤ 8 := by exact_mod_cast near_card x
  linarith only [hh,long_price hm hi hc,exp_quarter,exp_one_lt_d9,
    mul_le_mul_of_nonneg_right he (sub_nonneg.mpr (one_le_exp (by norm_num : (0:ℝ)≤1/4)))]

end QXY.Weave
