module

public import QXY.PositiveTurn
public import QXY.DegreeGrid14
public import QXY.DegreeGrid15
public import QXY.DegreeGrid16
public import QXY.DegreeGrid17
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! All normalized midpoints up to 31 percent of the shifted spin length are covered. -/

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


set_option maxRecDepth 4096
set_option maxHeartbeats 8000000

theorem trusted1 : Grid1.book.Trusted := by
  refine ⟨Grid1.checked,?_,?_,?_⟩
  · unfold Extension; decide +kernel
  · decide +kernel
  · unfold Entry; decide +kernel

theorem spans1 : Spans 0 11329 := trusted1.spans

theorem trusted2 : Grid2.book.Trusted := by
  refine ⟨Grid2.checked,?_,?_,?_⟩
  · unfold Extension; decide +kernel
  · decide +kernel
  · unfold Entry; decide +kernel

theorem spans2 : Spans 11329 13741 := trusted2.spans

theorem trusted3 : Grid3.book.Trusted := by
  refine ⟨Grid3.checked,?_,?_,?_⟩
  · unfold Extension; decide +kernel
  · decide +kernel
  · unfold Entry; decide +kernel

theorem spans3 : Spans 13741 15208 := trusted3.spans

theorem trusted4 : Grid4.book.Trusted := by
  refine ⟨Grid4.checked,?_,?_,?_⟩
  · unfold Extension; decide +kernel
  · decide +kernel
  · unfold Entry; decide +kernel

theorem spans4 : Spans 15208 16233 := trusted4.spans

theorem trusted5 : Grid5.book.Trusted := by
  refine ⟨Grid5.checked,?_,?_,?_⟩
  · unfold Extension; decide +kernel
  · decide +kernel
  · unfold Entry; decide +kernel

theorem spans5 : Spans 16233 17072 := trusted5.spans

theorem trusted6 : Grid6.book.Trusted := by
  refine ⟨Grid6.checked,?_,?_,?_⟩
  · unfold Extension; decide +kernel
  · decide +kernel
  · unfold Entry; decide +kernel

theorem spans6 : Spans 17072 17789 := trusted6.spans

theorem trusted7 : Grid7.book.Trusted := by
  refine ⟨Grid7.checked,?_,?_,?_⟩
  · unfold Extension; decide +kernel
  · decide +kernel
  · unfold Entry; decide +kernel

theorem spans7 : Spans 17789 18464 := trusted7.spans

theorem trusted8 : Grid8.book.Trusted := by
  refine ⟨Grid8.checked,?_,?_,?_⟩
  · unfold Extension; decide +kernel
  · decide +kernel
  · unfold Entry; decide +kernel

theorem spans8 : Spans 18464 19107 := trusted8.spans

theorem trusted9 : Grid9.book.Trusted := by
  refine ⟨Grid9.checked,?_,?_,?_⟩
  · unfold Extension; decide +kernel
  · decide +kernel
  · unfold Entry; decide +kernel

theorem spans9 : Spans 19107 19773 := trusted9.spans

theorem trusted10 : Grid10.book.Trusted := by
  refine ⟨Grid10.checked,?_,?_,?_⟩
  · unfold Extension; decide +kernel
  · decide +kernel
  · unfold Entry; decide +kernel

theorem spans10 : Spans 19773 20480 := trusted10.spans

theorem trusted11 : Grid11.book.Trusted := by
  refine ⟨Grid11.checked,?_,?_,?_⟩
  · unfold Extension; decide +kernel
  · decide +kernel
  · unfold Entry; decide +kernel

theorem spans11 : Spans 20480 21258 := trusted11.spans

theorem trusted12 : Grid12.book.Trusted := by
  refine ⟨Grid12.checked,?_,?_,?_⟩
  · unfold Extension; decide +kernel
  · decide +kernel
  · unfold Entry; decide +kernel

theorem spans12 : Spans 21258 22170 := trusted12.spans

theorem trusted13 : Grid13.book.Trusted := by
  refine ⟨Grid13.checked,?_,?_,?_⟩
  · unfold Extension; decide +kernel
  · decide +kernel
  · unfold Entry; decide +kernel

theorem spans13 : Spans 22170 23262 := trusted13.spans

theorem trusted14 : Grid14.book.Trusted := by
  refine ⟨Grid14.checked,?_,?_,?_⟩
  · unfold Extension; decide +kernel
  · decide +kernel
  · unfold Entry; decide +kernel

theorem spans14 : Spans 23262 24654 := trusted14.spans

theorem trusted15 : Grid15.book.Trusted := by
  refine ⟨Grid15.checked,?_,?_,?_⟩
  · unfold Extension; decide +kernel
  · decide +kernel
  · unfold Entry; decide +kernel

theorem spans15 : Spans 24654 26494 := trusted15.spans

theorem trusted16 : Grid16.book.Trusted := by
  refine ⟨Grid16.checked,?_,?_,?_⟩
  · unfold Extension; decide +kernel
  · decide +kernel
  · unfold Entry; decide +kernel

theorem spans16 : Spans 26494 29094 := trusted16.spans

theorem trusted17 : Grid17.book.Trusted := by
  refine ⟨Grid17.checked,?_,?_,?_⟩
  · unfold Extension; decide +kernel
  · decide +kernel
  · unfold Entry; decide +kernel

theorem spans17 : Spans 29094 31000 := trusted17.spans

theorem library : Library := by
  apply spans1.append
  apply spans2.append
  apply spans3.append
  apply spans4.append
  apply spans5.append
  apply spans6.append
  apply spans7.append
  apply spans8.append
  apply spans9.append
  apply spans10.append
  apply spans11.append
  apply spans12.append
  apply spans13.append
  apply spans14.append
  apply spans15.append
  apply spans16.append
  exact spans17

end Book

end QXY.Cascade
