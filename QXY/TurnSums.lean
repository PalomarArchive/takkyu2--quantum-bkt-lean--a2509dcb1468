module

public import QXY.TurnFloor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Separate the linear gain and the quadratic charge of a selected clock. -/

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

theorem surcharge_add (T : Finset I) (lft opp : I → Prop) (d : I → ℝ) (b : I → I → ℝ) :
    (∑ j ∈ T, ∑ k ∈ T, surcharge lft opp d b j k) =
      (∑ j ∈ T, keep lft d j)^2 + (∑ j ∈ T, rest lft d j)^2 - 6 * turns T lft opp b := by
  simp only [surcharge,turns,sum_sub_distrib,sum_add_distrib,← mul_sum,← sum_mul]
  rw [sum_comm (f:=fun j k => turn lft opp b k j)]
  ring

theorem Window.turn_lower (h : Window T d w f b) (hc : Chronology F S t e)
    (hi : i ∈ S) (h₀ : i ∉ T) (ht : T ⊆ S) :
    ((∑ j ∈ T, d j)^2/4 - 3*turns T (leftOf F i) (unlike e i) b)*F.h^2 ≤
      secondPart F i T f b/2 := by
  have hh := sum_le_sum fun j hj => sum_le_sum fun k hk => h.point_floor hc hi h₀ ht hj hk
  simp only [← sum_mul,sum_add_distrib,surcharge_add] at hh
  have he : (∑ j ∈ T, ∑ k ∈ T, if k = j then f j * F.a j i^2 else 0) =
      ∑ j ∈ T, f j * F.a j i^2 := sum_congr rfl fun j hj => by simp [hj]
  rw [he] at hh
  rw [secondPart,← sum_split (leftOf F i) T d]
  linarith only [hh,mul_nonneg (sq_nonneg
    ((∑ j ∈ T, keep (leftOf F i) d j)-(∑ j ∈ T, rest (leftOf F i) d j))) (sq_nonneg F.h)]

theorem line_gain (hc : Chronology F S t e) (hi : i ∈ S) (h₀ : i ∉ T) (ht : T ⊆ S)
    (f : I → ℝ) :
    -linearPart F i T f = 2*F.h*((∑ j ∈ T, posLine (leftOf F i) (unlike e i) f j)
      - ∑ j ∈ T, negLine (leftOf F i) (unlike e i) f j) := by
  rw [linearPart,← sum_neg_distrib,← sum_sub_distrib,mul_sum]
  refine sum_congr rfl fun j hj => ?_
  by_cases ha : e j = e i
  · simp [swing_cancel hc hi (ht hj) ha,posLine,negLine,unlike,keep,rest,ha]
  have hb : e i*e j = -1 := by
    rcases hc.signs.all i hi with hv|hv <;> rcases hc.signs.all _ (ht hj) with hu|hu <;>
      rw [hu,hv] at ha ⊢ <;> norm_num at *
  obtain ⟨hy,hz⟩ := pair_sign hc hi (ht hj) (fun hh => h₀ (hh ▸ hj))
  rw [mul_assoc,hb,neg_mul_neg, mul_one] at hz
  have hp := hc.hp
  rcases hy with hh|hh <;>
    simp [posLine,negLine,unlike,leftOf,keep,rest,ha,hz,hh,hp,not_lt_of_ge hp.le] <;> ring

end QXY.Cascade
