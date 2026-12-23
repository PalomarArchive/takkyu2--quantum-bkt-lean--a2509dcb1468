module

public import QXY.CoverRange
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Use the same book for both signs by reversing the chronological order. -/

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

variable {N J K D₀ m₀ k₀ : ℕ} {a₀ : ℝ}
variable {panel : Panel} {b₀ j₀ n₀ l₀ : ℕ}
namespace Book
variable {B₀ : Book} (R₀ : Book)


def upright (F : Mark.Field I) := if 0 ≤ F.c then F else negative F

theorem up_c (F : Mark.Field I) : (upright F).c = |F.c| := by
  unfold upright
  split_ifs with h
  · exact (abs_of_nonneg h).symm
  exact (abs_of_neg (lt_of_not_ge h)).symm

theorem up_h (F : Mark.Field I) : (upright F).h = F.h := by unfold upright; split <;> rfl

theorem up_weight (F : Mark.Field I) : (upright F).weight = F.weight := by
  unfold upright
  split
  · rfl
  exact funext (negative_weight F)

theorem up_ends (hh : MeanEnds F S e a) : MeanEnds (upright F) S e a := by
  unfold upright
  split
  · exact hh
  simp only [MeanEnds,negative,neg_add_eq_sub]
  unfold MeanEnds at hh
  rw [add_comm,abs_sub_comm,show -F.c-F.h*totalSign e S = -(F.c+F.h*totalSign e S) by ring,abs_neg]
  exact hh

theorem up_hop (F : Mark.Field I) (i : I) (S : Finset I) :
    |(upright F).atHop i S| = |F.atHop i S| := by
  unfold upright
  split
  · rfl
  simp only [Mark.Field.atHop,negative,sum_neg_distrib,← neg_add,abs_neg]

theorem up_time (ht : Chronology F S t e) : ∃ u, Chronology (upright F) S u e := by
  unfold upright
  split
  · exact ⟨_,ht⟩
  exact ⟨_,ht.turn⟩

theorem Library.level (ht : Library) (hr : |F.c| ≤ 31/100) (hh : F.h ≤ 1/393) :
    (ht.use F.c).AtLevel (upright F) := by
  obtain ⟨_,ha,hb⟩ := ht.spec hr
  exact ⟨by rwa [up_c],by rwa [up_c],by rwa [up_h]⟩

end Book

end QXY.Cascade
