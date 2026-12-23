module

public import QXY.Exposure
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Exact checks on the magnetic interval from 148 to 177 parts per thousand. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Polar

open QXY.Mark

namespace Cell3

def book : Budget where
  N := 259
  K := 115
  r := 42
  y := 2940/1000
  W := 343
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
  C := 2^82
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

theorem fees : Real.exp (debit (177/1000) (343/1000)) ≤ 12980/10000 ∧
    Real.exp (credit (177/1000) (343/1000)) ≤ 1/2+1 := by
  constructor
  · apply exp_fee (x:=25998/100000)
    · norm_num [debit,excessSlope,riseRate,curvature,termCoeff]
    all_goals norm_num
  apply exp_fee (x:=38929/100000)
  · norm_num [credit,excessSlope,riseRate,curvature,termCoeff]
  all_goals norm_num

set_option maxRecDepth 2048 in
set_option exponentiation.threshold 1000 in
theorem verify : fund.Check (177/1000) (1/1000)
    (levels 107 610 0 [958, 920, 867, 796, 702]/1000^610) (5/8) 610 230 := by
  refine blocks_ok rfl ?_ (by decide) (by decide) ?_ (by decide) ?_
  · constructor <;> norm_num [book,coversStep]
  · norm_num [book]
  norm_num [ReadySteps]

def row : Exposure where
  lo := 148/1000
  a := 177/1000
  P := book
  H := fund
  L := 230
  D := 610
  p := levels 107 610 0 [958, 920, 867, 796, 702]/1000^610
  nonneg := by norm_num
  size := by decide
  halve := rfl
  top := by change (1:ℝ) ≤ 1; norm_num
  tilt := rfl
  price := fee_by_bits (k:=82) (by norm_num)
  check := verify
  box F hF hc hh := by
    refine rational_box (R:=343/1000) hF hc hh (by norm_num) (by norm_num)
      (by norm_num [book]) rfl fees.1 fees.2 ?_
    norm_num [book]

end Cell3

end QXY.Polar
