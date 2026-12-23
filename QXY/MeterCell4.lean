module

public import QXY.Exposure
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Exact checks on the magnetic interval from 177 to 206 parts per thousand. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Polar

open QXY.Mark

namespace Cell4

def book : Budget where
  N := 241
  K := 106
  r := 40
  y := 3000/1000
  W := 323
  active := by decide
  order := by decide
  fit := by decide
  slope := by norm_num
  body := by norm_num
  gap := by norm_num

def fund : Fund book where
  u := 1/2
  β := 97/100
  d := 34/100
  η := 9/20
  v := 680/1000
  C := 2^76
  blank := by norm_num
  value := by norm_num
  lower := by norm_num
  upper := by norm_num
  hold := by norm_num
  tilt := by norm_num
  marked := by norm_num
  start := by norm_num
  backs := fee_test_binom (j:=680) (by decide)
  risk := by norm_num
  stand := by norm_num

theorem fees : Real.exp (debit (206/1000) (323/1000)) ≤ 13031/10000 ∧
    Real.exp (credit (206/1000) (323/1000)) ≤ 1/2+97/100 := by
  constructor
  · apply exp_fee (x:=26384/100000)
    · norm_num [debit,excessSlope,riseRate,curvature,termCoeff]
    all_goals norm_num
  apply exp_fee (x:=38245/100000)
  · norm_num [credit,excessSlope,riseRate,curvature,termCoeff]
  all_goals norm_num

set_option maxRecDepth 2048 in
set_option exponentiation.threshold 1000 in
theorem verify : fund.Check (206/1000) (1/1000)
    (levels 102 585 0 [951, 912, 858, 789, 698]/1000^585) (5/8) 585 212 := by
  refine blocks_ok rfl ?_ (by decide) (by decide) ?_ (by decide) ?_
  · constructor <;> norm_num [book,coversStep]
  · norm_num [book]
  norm_num [ReadySteps]

def row : Exposure where
  lo := 177/1000
  a := 206/1000
  P := book
  H := fund
  L := 212
  D := 585
  p := levels 102 585 0 [951, 912, 858, 789, 698]/1000^585
  nonneg := by norm_num
  size := by decide
  halve := rfl
  top := by change (97/100:ℝ) ≤ 1; norm_num
  tilt := rfl
  price := fee_by_bits (k:=76) (by norm_num)
  check := verify
  box F hF hc hh := by
    refine rational_box (R:=323/1000) hF hc hh (by norm_num) (by norm_num)
      (by norm_num [book]) rfl fees.1 fees.2 ?_
    norm_num [book]

end Cell4

end QXY.Polar
