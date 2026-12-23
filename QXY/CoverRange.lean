module

public import QXY.FullCover
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Choose any certified book whose interval contains the absolute midpoint. -/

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


variable {i₀ : ℕ}

def Spans (a b : ℕ) :=
  ∀ r : ℝ, a/100000 ≤ r → r ≤ b/100000 →
    ∃ P : Book, P.Trusted ∧ P.panel.lower ≤ r ∧ r ≤ P.panel.upper

theorem Trusted.spans (h : B₀.Trusted) : Spans B₀.panel.lo B₀.panel.hi :=
  fun _ ha hb => ⟨B₀,h,ha,hb⟩

theorem Spans.append (h : Spans i₀ j₀) (g : Spans j₀ k₀) : Spans i₀ k₀ := by
  intro r ha hb
  rcases le_total r (j₀/100000:ℝ) with hx|hx
  · exact h r ha hx
  exact g r hx hb

def Library : Prop := Spans 0 31000

theorem Library.has (ht : Library) (hr : |r| ≤ 31/100) :
    ∃ P : Book, P.Trusted ∧ P.panel.lower ≤ |r| ∧ |r| ≤ P.panel.upper := by
  exact ht |r| (by norm_num) (by norm_num; linarith)

def Library.use (ht : Library) (r : ℝ) :=
  (ht.has (show |min |r| (31/100)| ≤ 31/100 from by
    rw [abs_of_nonneg (le_min (abs_nonneg _) (by norm_num))]; exact min_le_right ..)).choose

theorem Library.spec (ht : Library) (hr : |r| ≤ 31/100) :
    (ht.use r).Trusted ∧ (ht.use r).panel.lower ≤ |r| ∧ |r| ≤ (ht.use r).panel.upper := by
  have hh : |min |r| (31/100)| ≤ 31/100 := by rw [min_eq_left hr,abs_abs]; exact hr
  change (ht.has hh).choose.Trusted ∧ (ht.has hh).choose.panel.lower ≤ |r| ∧ |r| ≤ (ht.has hh).choose.panel.upper
  have hz := (ht.has hh).choose_spec
  exact ⟨hz.1, hz.2.1.trans (by rw [min_eq_left hr,abs_abs]), (show |r| ≤ |min |r| (31/100)| by rw [min_eq_left hr,abs_abs]).trans hz.2.2⟩

end Book

end QXY.Cascade
