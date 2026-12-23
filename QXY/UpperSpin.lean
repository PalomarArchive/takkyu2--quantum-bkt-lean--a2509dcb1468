module

public import QXY.PieceLoss
public import QXY.ProfileWind
public import QXY.MarkBridge
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Convert the physical endpoint data to the centered field covered by the table. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Weave

open QXY.Ray QXY.Rough QXY.Mark QXY.Polar QXY.Cascade QXY.Mosaic

variable {m n d : ℕ} {σ τ : State m n} {x : Site n} {a : Arc n} {b : Bool}
variable {s t : Frame n d} {u : Event (TypeArc n)} {E A : Finset (Moment n)} {j k l : ℕ}

def Size (m : ℕ) := 196 ≤ spin m

theorem Size.lower (hm : Size m) : 393/2 ≤ cap m := by
  rw [cap]; unfold Size at hm; linarith

def Interior (σ τ : State m n) (x : Site n) :=
  averageSq σ τ x ≤ (31/100:ℝ)^2*cap m^2 ∧ gauge (σ x) ≤ 41 ∧ gauge (τ x) ≤ 41

def program (σ τ : State m n) (x : Site n) := Book.library.use (Mark.phase σ τ x).c
def fieldAt (σ τ : State m n) (x : Site n) := Book.upright (Mark.phase σ τ x)

theorem trust (σ τ : State m n) (x : Site n) : (program σ τ x).Trusted :=
  Book.library.trusted _

theorem Size.mesh (hm : Size m) (σ τ : State m n) (x : Site n) :
    (Mark.phase σ τ x).h ≤ 1/393 := by
  change 1/(2*cap m) ≤ _
  rw [div_le_iff₀ (mul_pos (by norm_num) (cap_pos _))]
  linarith [hm.lower]

theorem Interior.center (h : Interior σ τ x) : |(Mark.phase σ τ x).c| ≤ 31/100 :=
  mid_bound h.1 (by norm_num)

theorem Interior.level (h : Interior σ τ x) (hm : Size m) :
    (program σ τ x).AtLevel (fieldAt σ τ x) :=
  Book.library.level h.center (hm.mesh σ τ x)

theorem Interior.mean (h : Interior σ τ x) :
    |mz (σ x)|+|mz (τ x)| ≤ 2*(31/100) * cap m := by
  have hp := cap_pos m
  have he := h.1
  unfold averageSq at he
  have hh := sq_nonneg (|mz (σ x)|-|mz (τ x)|)
  apply le_of_sq_le_sq _ (by positivity)
  rw [add_sq,sq_abs,sq_abs]
  rw [sub_sq,sq_abs,sq_abs] at hh
  linarith only [hh,he]

theorem Interior.ends (h : Interior σ τ x) {d : ℕ} {I : Type} [Fintype I]
    {s : Schedule d I} (p : I → Arc n) (hs : Separate s)
    (hx : (σ x).val + changeAt p x s = (τ x).val) :
    MeanEnds (Mark.phase σ τ x) (inc x (cloud p s)) (fun u => jump x u.2)
      (31/100) := by
  have hp := cap_pos m
  have hz := show changeAt p x s = (τ x).val - ((σ x).val:ℝ) by linarith
  rw [MeanEnds,sign_change p x hs,hz,
    show (Mark.phase σ τ x).c-(Mark.phase σ τ x).h*((τ x).val-((σ x).val:ℝ)) =
      mz (σ x)/cap m by unfold Mark.phase mz; dsimp only; field_simp; ring,
    show (Mark.phase σ τ x).c+(Mark.phase σ τ x).h*((τ x).val-((σ x).val:ℝ)) =
      mz (τ x)/cap m by unfold Mark.phase mz; dsimp only; field_simp; ring,
    abs_div,abs_div,abs_of_pos hp,← add_div,div_le_iff₀ hp]
  exact h.mean

end QXY.Weave
