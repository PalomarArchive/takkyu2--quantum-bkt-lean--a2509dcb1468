module

public import QXY.Exposure
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Exact checks on the magnetic interval from 110 to 148 parts per thousand. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Polar

open QXY.Mark

namespace Cell2

def book : Budget where
  N := 278
  K := 124
  r := 44
  y := 2880/1000
  W := 363
  active := by decide
  order := by decide
  fit := by decide
  slope := by norm_num
  body := by norm_num
  gap := by norm_num

def fund : Fund book where
  u := 1/2
  β := 1
  d := 1/3
  η := 9/20
  v := 675/1000
  C := 2^88
  blank := by norm_num
  value := by norm_num
  lower := by norm_num
  upper := by norm_num
  hold := by norm_num
  tilt := by norm_num
  marked := by norm_num
  start := by norm_num
  backs := fee_test_binom (j:=675) (by decide)
  risk := by norm_num
  stand := by norm_num

theorem fees : Real.exp (debit (148/1000) (363/1000)) ≤ 12903/10000 ∧
    Real.exp (credit (148/1000) (363/1000)) ≤ 1/2+1 := by
  constructor
  · apply exp_fee (x:=25406/100000)
    · norm_num [debit,excessSlope,riseRate,curvature,termCoeff]
    all_goals norm_num
  apply exp_fee (x:=39481/100000)
  · norm_num [credit,excessSlope,riseRate,curvature,termCoeff]
  all_goals norm_num

set_option maxRecDepth 2048 in
set_option exponentiation.threshold 1000 in
theorem verify : fund.Check (148/1000) (1/1000)
    (levels 95 635 0 [970, 941, 901, 849, 782, 696]/1000^635) (5/8) 635 248 := by
  refine blocks_ok rfl ?_ (by decide) (by decide) ?_ (by decide) ?_
  · constructor <;> norm_num [book,coversStep]
  · norm_num [book]
  norm_num [ReadySteps]

def row : Exposure where
  lo := 110/1000
  a := 148/1000
  P := book
  H := fund
  L := 248
  D := 635
  p := levels 95 635 0 [970, 941, 901, 849, 782, 696]/1000^635
  nonneg := by norm_num
  size := by decide
  halve := rfl
  top := by change (1:ℝ) ≤ 1; norm_num
  tilt := rfl
  price := fee_by_bits (k:=88) (by norm_num)
  check := verify
  box F hF hc hh := by
    refine rational_box (R:=363/1000) hF hc hh (by norm_num) (by norm_num)
      (by norm_num [book]) rfl fees.1 fees.2 ?_
    norm_num [book]

end Cell2

end QXY.Polar
