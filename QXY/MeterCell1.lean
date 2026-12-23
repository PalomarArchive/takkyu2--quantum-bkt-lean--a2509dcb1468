module

public import QXY.Exposure
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Exact checks on the magnetic interval from 0 to 110 parts per thousand. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Polar

open QXY.Mark

namespace Cell1

def book : Budget where
  N := 296
  K := 134
  r := 50
  y := 2790/1000
  W := 388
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
  C := 2^96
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

theorem fees : Real.exp (debit (110/1000) (388/1000)) ≤ 12739/10000 ∧
    Real.exp (credit (110/1000) (388/1000)) ≤ 1/2+1 := by
  constructor
  · apply exp_fee (x:=24130/100000)
    · norm_num [debit,excessSlope,riseRate,curvature,termCoeff]
    all_goals norm_num
  apply exp_fee (x:=39742/100000)
  · norm_num [credit,excessSlope,riseRate,curvature,termCoeff]
  all_goals norm_num

set_option maxRecDepth 2048 in
set_option exponentiation.threshold 1000 in
theorem verify : fund.Check (110/1000) (1/1000)
    (levels 119 670 0 [973, 937, 884, 810, 709]/1000^670) (5/8) 670 268 := by
  refine blocks_ok rfl ?_ (by decide) (by decide) ?_ (by decide) ?_
  · constructor <;> norm_num [book,coversStep]
  · norm_num [book]
  norm_num [ReadySteps]

def row : Exposure where
  lo := 0/1000
  a := 110/1000
  P := book
  H := fund
  L := 268
  D := 670
  p := levels 119 670 0 [973, 937, 884, 810, 709]/1000^670
  nonneg := by norm_num
  size := by decide
  halve := rfl
  top := by change (1:ℝ) ≤ 1; norm_num
  tilt := rfl
  price := fee_by_bits (k:=96) (by norm_num)
  check := verify
  box F hF hc hh := by
    refine rational_box (R:=388/1000) hF hc hh (by norm_num) (by norm_num)
      (by norm_num [book]) rfl fees.1 fees.2 ?_
    norm_num [book]

end Cell1

end QXY.Polar
