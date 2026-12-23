module

public import QXY.StarSlope
public import QXY.ShieldStep
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A first annular correction with exact scale 173/200. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Rings

open QXY.Ray

variable {m h r n : ℕ} {x y u v : Plane} {z a b : ℝ}
variable {f g : Plane → ℝ} {L w : ℝ}

theorem focus_rat (hf : Simple f) : Ratio (focus f) :=
  ((((hf _).add (hf _)).add (hf _)).add (hf _)).div ⟨4,by norm_num⟩

theorem polished_ready : Ready 1 3 (173/200) := by
  refine ⟨⟨173/200,by norm_num⟩,by norm_num,by norm_num,polished,?_,?_⟩
  · intro g f a
    have he : focus (g-a • f) = focus g-a*focus f := by
      simp only [focus,midpoint4,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
      ring
    ext x
    simp only [polished,tint,centered,he,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    ring
  intro f L hf hs hl
  refine ⟨?_,?_,?_,?_,?_,polished_cost f⟩
  · intro x
    have h₁ : Ratio (173*(scaleAt x:ℝ)) := (show Ratio 173 from ⟨173,by norm_num⟩).mul (ration_nat _)
    exact ((h₁.mul ((hf x).sub (focus_rat hf))).div ⟨20000,by norm_num⟩).add
      ((show Ratio (173/200) from ⟨173/200,by norm_num⟩).mul (focus_rat hf))
  · intro x hx
    have he : scaleAt x = 100 := by simp [scaleAt,show ¬lev x ≤ 1 by omega,show lev x ≠ 2 by omega]
    rw [polished,tint,he,centered]
    push_cast
    ring
  · intro x hx
    simp [polished,tint,scaleAt,hx,show lev (0:Plane) ≤ 1 by simp [lev_eq]]
  · intro a b h x hx
    obtain ⟨h₁,h₂⟩ := focus_between (f:=f) (a:=a) (b:=b) (fun x hx => h x (by omega))
    obtain ⟨h₃,h₄⟩ := h x hx
    have h₅ : 0 ≤ (100:ℝ)-scaleAt x := sub_nonneg.mpr (by exact_mod_cast scale_max x)
    have h₆ := Nat.cast_nonneg (α:=ℝ) (scaleAt x)
    unfold polished tint centered
    constructor <;> linarith only [mul_le_mul_of_nonneg_left h₁ h₅,mul_le_mul_of_nonneg_left h₂ h₅,
      mul_le_mul_of_nonneg_left h₃ h₆,mul_le_mul_of_nonneg_left h₄ h₆]
  intro x y h
  rcases le_total (scaleAt x) (scaleAt y) with ha|ha
  · exact polished_step hs hl h ha
  rw [abs_sub_comm]
  exact polished_step hs hl (by rwa [sep_symm]) ha

end QXY.Rings
