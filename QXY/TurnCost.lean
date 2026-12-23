module

public import QXY.CrossPairs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Two upper estimates on the weighted number of crossings, one using both orientations. -/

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

def keep (c : I → Prop) (f : I → ℝ) (j : I) : ℝ := if c j then f j else 0
def rest (c : I → Prop) (f : I → ℝ) (j : I) : ℝ := if c j then 0 else f j
def posLine (lft opp : I → Prop) (f : I → ℝ) := keep lft (keep opp f)
def negLine (lft opp : I → Prop) (f : I → ℝ) := rest lft (keep opp f)
def spare (lft opp : I → Prop) (w : I → ℝ) := rest lft (rest opp w)

theorem sum_split (lft : I → Prop) (S : Finset I) (f : I → ℝ) :
    (∑ j ∈ S, keep lft f j) + ∑ j ∈ S, rest lft f j = ∑ j ∈ S, f j := by
  rw [← sum_add_distrib]; refine sum_congr rfl fun j _ => ?_
  unfold keep rest; split <;> simp

def turn (lft opp : I → Prop) (b : I → I → ℝ) (j k : I) :=
  if lft j ∧ ¬lft k ∧ (opp j ∨ opp k) then b j k else 0

def turns (S : Finset I) (lft opp : I → Prop) (b : I → I → ℝ) :=
  ∑ j ∈ S, ∑ k ∈ S, turn lft opp b j k

theorem Window.turn_cost (h : Window S d w f b) (lft opp : I → Prop) (hj : j ∈ S) (hk : k ∈ S) :
    turn lft opp b j k ≤ posLine lft opp f j * spare lft opp w k +
      keep lft w j * negLine lft opp f k := by
  have hp := zero_le_one.trans (h.ge _ hj)
  have hq := zero_le_one.trans (h.ge _ hk)
  have hx := h.pos hj
  have hy := h.pos hk
  by_cases he : lft j ∧ ¬lft k ∧ (opp j ∨ opp k)
  · obtain ⟨hl,hr,hg⟩ := he
    by_cases hu : opp k
    · simpa [turn,posLine,spare,negLine,keep,rest,hu,hl,hr] using h.lift _ hj _ hk
    simpa [turn,posLine,spare,negLine,keep,rest,hu,hl,hr,hg.resolve_right hu,
      h.comm _ hk _ hj,mul_comm] using h.lift _ hk _ hj
  rw [turn,ite_eq_right he]
  unfold posLine spare negLine keep rest
  split_ifs <;> positivity

theorem Window.turn_total (h : Window S d w f b) (lft opp : I → Prop) :
    turns S lft opp b ≤ (∑ j ∈ S, keep lft w j)*(∑ j ∈ S, rest lft w j) := by
  rw [turns,sum_mul]
  refine sum_le_sum fun j hj => ?_
  rw [mul_sum]
  refine sum_le_sum fun k hk => ?_
  by_cases he : lft j ∧ ¬lft k ∧ (opp j ∨ opp k)
  · rw [turn,ite_eq_left he,keep,ite_eq_left he.1,rest,ite_eq_right he.2.1]
    exact h.cap hj hk
  have hp := zero_le_one.trans (h.ge _ hj)
  have hq := zero_le_one.trans (h.ge _ hk)
  rw [turn,ite_eq_right he]
  unfold keep rest; split_ifs <;> positivity

theorem Window.turn_lines (h : Window S d w f b) (lft opp : I → Prop)
    (hw : ∑ j ∈ S, w j ≤ W) :
    turns S lft opp b ≤ (∑ j ∈ S, posLine lft opp f j)*(∑ j ∈ S, spare lft opp w j)
      + (W-(∑ j ∈ S, spare lft opp w j))*(∑ j ∈ S, negLine lft opp f j) := by
  have hl : ∑ j ∈ S, keep lft w j ≤ W-∑ j ∈ S, spare lft opp w j := by
    rw [le_sub_iff_add_le,← sum_add_distrib]
    refine le_trans (sum_le_sum ?_) hw
    intro j hj
    have hp := zero_le_one.trans (h.ge _ hj)
    unfold spare keep rest; split_ifs <;> linarith
  refine le_trans (sum_le_sum fun j hj => sum_le_sum fun k hk => h.turn_cost lft opp hj hk) ?_
  simp only [sum_add_distrib,← mul_sum,← sum_mul]
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_right hl (sum_nonneg fun j hj => ?_))
  have := h.pos hj
  unfold negLine rest keep; split_ifs <;> positivity

end QXY.Cascade
