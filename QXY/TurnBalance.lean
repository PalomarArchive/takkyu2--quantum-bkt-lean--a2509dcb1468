module

public import QXY.TurnSums
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A large first-order gain leaves fewer crossing pairs. The resulting estimate holds for any processing order. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Cascade

open QXY.Mark QXY.Ray QXY.Polar

variable {I : Type} {S T A B : Finset I} {i j : I} {w f g e d : I → ℝ} {b : I → I → ℝ}
    {m l : ℕ} {x y z : ℝ}
variable {M u r p a v D R : ℝ} {q φ ψ : Finset I → ℝ} {F : Mark.Field I}
  {t : I → ℝ} {k : I}
open Real
variable {W G C P V H L U : ℝ}

variable {lft opp : I → Prop}

theorem Window.balance (h : Window S d w f b) (lft opp : I → Prop)
    (hw : ∑ j ∈ S, w j ≤ W) :
    (∑ j ∈ S, posLine lft opp f j)+(∑ j ∈ S, negLine lft opp f j)+
      (∑ j ∈ S, spare lft opp w j) ≤ W := by
  rw [posLine,negLine,sum_split,← sum_add_distrib]
  refine le_trans (sum_le_sum ?_) hw
  intro j hj
  have he := (h.single _ hj).2
  have hp := zero_le_one.trans (h.ge _ hj)
  unfold spare keep rest; split_ifs <;> linarith

theorem Window.square_cost (h : Window S d w f b) (lft opp : I → Prop)
    (hw : ∑ j ∈ S, w j ≤ W) : turns S lft opp b ≤ W^2/4 := by
  have hp : 0 ≤ ∑ j ∈ S, w j := sum_nonneg fun _ hj => zero_le_one.trans (h.ge _ hj)
  have ht := pow_le_pow_left₀ hp hw 2
  rw [← sum_split lft S w] at ht
  linarith only [h.turn_total lft opp,ht,sq_nonneg
    ((∑ j ∈ S, keep lft w j)-(∑ j ∈ S, rest lft w j))]

theorem large_diff (hp : 0 ≤ W) (hb : 0 ≤ y) (hl : W/2 ≤ x-y) (hw : x+y+z ≤ W)
    (ht : D ≤ x*z+(W-z)*y) : D ≤ (x-y)*(W-(x-y)) := by
  linarith only [ht,mul_nonneg (sub_nonneg.mpr hw) (show 0 ≤ x-y by linarith),
    mul_nonneg hb (sub_nonneg.mpr hl)]

theorem Window.envelope (h : Window S d w f b) (lft opp : I → Prop)
    (hw : ∑ j ∈ S, w j ≤ W) :
    ∃ v, 0 ≤ v ∧
      (∑ j ∈ S, posLine lft opp f j)-(∑ j ∈ S, negLine lft opp f j) ≤ W/2+v ∧
      turns S lft opp b ≤ W^2/4-v^2 := by
  let x := ∑ j ∈ S, posLine lft opp f j
  let y := ∑ j ∈ S, negLine lft opp f j
  rcases le_total (x-y) (W/2) with he|he
  · exact ⟨0,le_rfl,by simpa using he,by simpa using h.square_cost lft opp hw⟩
  have hy : 0 ≤ y := by
    refine sum_nonneg fun j hj => ?_
    have := h.pos hj
    unfold negLine keep rest; split_ifs <;> positivity
  refine ⟨x-y-W/2,sub_nonneg.mpr he,le_of_eq (by ring),?_⟩
  have hp := (sum_nonneg fun j hj => zero_le_one.trans (h.ge _ hj)).trans hw
  linarith only [large_diff hp hy he (h.balance lft opp hw) (h.turn_lines lft opp hw)]

end QXY.Cascade
