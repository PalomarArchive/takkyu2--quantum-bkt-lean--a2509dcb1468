module

public import QXY.GatePolynomial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Rational Bernstein coefficients for the tilted endpoint inequality. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Polar

open Real

variable {x u v a b c w : ℝ}

theorem certify0 (hl : 0/100 ≤ x) (hh : x ≤ 67/100) : slack x ≤ margin x := by
  have hv := sub_nonneg.mpr hl
  have hu := sub_nonneg.mpr hh
  apply certify (a := 26/100) (b := 2335/1000) (by linarith) (by linarith)
    (grow_128 (by norm_num) (by norm_num))
  have he : poly (26/100) (2335/1000) x =
      (252817088400000000*(67/100-x)^4 +
       3251897539873600000*(x-0/100)^1*(67/100-x)^3 +
       7656871466549793600*(x-0/100)^2*(67/100-x)^2 +
       5114136542024882400*(x-0/100)^3*(67/100-x)^1 +
       182136471872320000*(x-0/100)^4) /
        (10^19*(67/100)^4) := by unfold poly slopePoly p; ring
  rw [he]
  positivity

theorem certify1 (hl : 67/100 ≤ x) (hh : x ≤ 146/100) : slack x ≤ margin x := by
  have hv := sub_nonneg.mpr hl
  have hu := sub_nonneg.mpr hh
  apply certify (a := 112/100) (b := 1034/1000) (by linarith) (by linarith)
    (grow_128 (by norm_num) (by norm_num))
  have he : poly (112/100) (1034/1000) x =
      (576942934550640000*(146/100-x)^4 +
       5168137066818814400*(x-67/100)^1*(146/100-x)^3 +
       10755839019494977920*(x-67/100)^2*(146/100-x)^2 +
       6765991346941413120*(x-67/100)^3*(146/100-x)^1 +
       366640238999098880*(x-67/100)^4) /
        (10^19*(79/100)^4) := by unfold poly slopePoly p; ring
  rw [he]
  positivity

theorem certify2 (hl : 146/100 ≤ x) (hh : x ≤ 208/100) : slack x ≤ margin x := by
  have hv := sub_nonneg.mpr hl
  have hu := sub_nonneg.mpr hh
  apply certify (a := 180/100) (b := 541/1000) (by linarith) (by linarith)
    (grow_128 (by norm_num) (by norm_num))
  have he : poly (180/100) (541/1000) x =
      (661180216156314880*(208/100-x)^4 +
       4099912603803383040*(x-146/100)^1*(208/100-x)^3 +
       7081803303090301440*(x-146/100)^2*(208/100-x)^2 +
       3950332886637721600*(x-146/100)^3*(208/100-x)^1 +
       260675510235248640*(x-146/100)^4) /
        (10^19*(62/100)^4) := by unfold poly slopePoly p; ring
  rw [he]
  positivity

theorem certify3 (hl : 208/100 ≤ x) (hh : x ≤ 276/100) : slack x ≤ margin x := by
  have hv := sub_nonneg.mpr hl
  have hu := sub_nonneg.mpr hh
  apply certify (a := 239/100) (b := 307/1000) (by linarith) (by linarith)
    (grow_128 (by norm_num) (by norm_num))
  have he : poly (239/100) (307/1000) x =
      (270909958509821440*(276/100-x)^4 +
       2772892856462423040*(x-208/100)^1*(276/100-x)^3 +
       5492612439994037760*(x-208/100)^2*(276/100-x)^2 +
       3249684793440163840*(x-208/100)^3*(276/100-x)^1 +
       220801879491409920*(x-208/100)^4) /
        (10^19*(68/100)^4) := by unfold poly slopePoly p; ring
  rw [he]
  positivity

theorem certify4 (hl : 276/100 ≤ x) (hh : x ≤ 410/100) : slack x ≤ margin x := by
  have hv := sub_nonneg.mpr hl
  have hu := sub_nonneg.mpr hh
  apply certify (a := 325/100) (b := 134/1000) (by linarith) (by linarith)
    (grow_128 (by norm_num) (by norm_num))
  have he : poly (325/100) (134/1000) x =
      (76575352135505920*(410/100-x)^4 +
       7221751002204861440*(x-276/100)^1*(410/100-x)^3 +
       20418703950969811200*(x-276/100)^2*(410/100-x)^2 +
       17694273640958272000*(x-276/100)^3*(410/100-x)^1 +
       4168966233383840000*(x-276/100)^4) /
        (10^19*(134/100)^4) := by unfold poly slopePoly p; ring
  rw [he]
  positivity

theorem budget_range (hx : 0 ≤ x) (hu : x ≤ 41/10) : slack x ≤ margin x := by
  rcases le_total x (67/100) with h₀|h₀
  · exact certify0 (by linarith) h₀
  rcases le_total x (146/100) with h₁|h₁
  · exact certify1 h₀ h₁
  rcases le_total x (208/100) with h₂|h₂
  · exact certify2 h₁ h₂
  rcases le_total x (276/100) with h₃|h₃
  · exact certify3 h₂ h₃
  exact certify4 h₃ (by linarith)

theorem budget_tail (hx : 41/10 ≤ x) : slack x ≤ 0 := by
  have hh := sub_nonneg.mpr hx
  have hp := p_ok (x:=x) (by linarith)
  have he : slopePoly x = (1136255008000000000 +
      12628605120000000000*(x-41/10)^1 +
      3253318200000000000*(x-41/10)^2 +
      174798000000000000*(x-41/10)^3) / 10^19 := by unfold slopePoly p; ring
  have hn : 0 ≤ slopePoly x := by rw [he]; positivity
  rw [paid_poly (by linarith),neg_nonneg] at hn
  exact nonpos_of_mul_nonpos_left hn (by positivity)

end QXY.Polar
