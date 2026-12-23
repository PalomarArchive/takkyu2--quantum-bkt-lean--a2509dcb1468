module

public import QXY.StarCharge
public import QXY.FoldSquare
public import QXY.CornerSquares
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Reassemble the reflection sectors after centering at the four corners. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Rings

open QXY.Ray

variable {m h r n : ℕ} {x y u v : Plane} {z a b : ℝ}
variable {f g : Plane → ℝ} {L w : ℝ}

def Paid (f : Plane → ℝ) :=
  series (edges 3) (tint f) ≤ series (edges 3) f

theorem Mirror.paid {A : Plane → Plane} {f : Plane → ℝ} (ha : Mirror A)
    (hd : ∀ x, scaleAt (A x) = scaleAt x)
    (h₁ : Paid (f + f ∘ A)) (h₂ : Paid (f - f ∘ A)) : Paid f := by
  have he : tint (f + f ∘ A) = tint f + (tint f) ∘ A := by
    ext x
    simp only [tint,Pi.add_apply,Function.comp_apply,hd]
    ring
  have hh : tint (f - f ∘ A) = tint f - (tint f) ∘ A := by
    ext x
    simp only [tint,Pi.sub_apply,Function.comp_apply,hd]
    ring
  have ht := add_le_add h₁ h₂
  rw [he,hh,series_par,series_par,ha.preserves,ha.preserves] at ht
  unfold Paid
  linarith only [ht]

theorem mirror_x_odd (f : Plane → ℝ) : Paid (f-f ∘ reflectX) := by
  apply star_factor (U:=oddX)
  rintro ⟨x,y⟩ hx
  obtain ⟨ha,hb⟩ := oddX_ready _ hx
  exact ⟨ha,fun he => by have hh := hb he; simp only at hh; simp [reflectX,hh]⟩

theorem mirror_y_odd (f : Plane → ℝ) : Paid (f-f ∘ reflectY) := by
  apply star_factor (U:=oddY)
  rintro ⟨x,y⟩ hx
  obtain ⟨ha,hb⟩ := oddY_ready _ hx
  exact ⟨ha,fun he => by have hh := hb he; simp only at hh; simp [reflectY,hh]⟩

def centered (f : Plane → ℝ) (x : Plane) := f x - focus f

theorem mirror_both (f : Plane → ℝ) :
    let g := centered f + centered f ∘ reflectX
    Paid (g + g ∘ reflectY) := by
  intro g
  apply star_factor (U:=bothEven)
  rintro ⟨x,y⟩ hx
  obtain ⟨ha,hb⟩ := even_ready _ hx
  refine ⟨ha,fun he => ?_⟩
  obtain ⟨hx,hy⟩ := hb he
  simp only at hx hy
  rcases (show x = 1 ∨ x = -1 by omega) with rfl|rfl <;>
    rcases (show y = 1 ∨ y = -1 by omega) with rfl|rfl <;>
    simp [g,reflectX,reflectY,centered,focus,midpoint4] <;> ring

theorem center_paid (f : Plane → ℝ) : Paid (centered f) := by
  refine mirror_x.paid ?_ (mirror_y.paid ?_ (mirror_both f) (mirror_y_odd _)) (mirror_x_odd _)
  all_goals intro x; simp [reflectX,reflectY,scaleAt,lev_eq]

def polished (f : Plane → ℝ) (x : Plane) := tint (centered f) x + 173/200*focus f

theorem polished_cost (f : Plane → ℝ) : series (edges 3) (polished f) ≤ series (edges 3) f := by
  have h := center_paid f
  unfold Paid at h
  simpa only [series,polished,centered,add_sub_add_right_eq_sub,sub_sub_sub_cancel_right] using h

end QXY.Rings
