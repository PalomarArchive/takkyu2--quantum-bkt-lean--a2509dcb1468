module

public import QXY.StarDecompose
public import QXY.AnchorValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Local oscillation bound for the first weighted average. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Rings

open QXY.Ray

variable {m h r n : ℕ} {x y u v : Plane} {z a b : ℝ}
variable {f g : Plane → ℝ} {L w : ℝ}

theorem focus_between (h : Between 1 f a b) : a ≤ focus f ∧ focus f ≤ b := by
  have h₁ := h (-1,-1) (by simp [lev_eq])
  have h₂ := h (1,-1) (by simp [lev_eq])
  have h₃ := h (1,1) (by simp [lev_eq])
  have h₄ := h (-1,1) (by simp [lev_eq])
  unfold focus midpoint4
  constructor <;> linarith

theorem focus_bound (h : Slope f L) (hl : 0 ≤ L) (x : Plane) :
    |centered f x| ≤ ((lev x:ℝ)+1)*L := by
  have hp : Between 1 f (f x-((lev x:ℝ)+1)*L) (f x+((lev x:ℝ)+1)*L) := by
    intro y hy
    have ht : sep y x ≤ lev x + 1 := by
      have hh := sep_tri y 0 x
      rw [sep_symm 0 x] at hh
      unfold lev at hy ⊢
      omega
    have hm := abs_le.mp ((h y x).trans (mul_le_mul_of_nonneg_right
      (show (sep y x:ℝ) ≤ lev x + 1 by exact_mod_cast ht) hl))
    constructor <;> linarith
  obtain ⟨h₁,h₂⟩ := focus_between hp
  unfold centered
  rw [abs_le]; constructor <;> linarith

theorem scale_change (x y : Plane) :
    ((scaleAt y:ℝ)-scaleAt x)*((lev x:ℝ)+1) + scaleAt y ≤ 300 := by
  have ha : (scaleAt y:ℝ) ≤ 100 := by exact_mod_cast scale_max y
  have hh : 0 ≤ (lev x:ℝ) := by positivity
  by_cases h : lev x ≤ 1
  · have ht : (lev x:ℝ) ≤ 1 := by exact_mod_cast h
    have he : scaleAt x = 0 := ite_eq_left h
    rw [he,Nat.cast_zero]
    nlinarith
  by_cases h' : lev x = 2
  · have ht : 77 ≤ (scaleAt x:ℝ) := by
      unfold scaleAt
      rw [ite_eq_right h,ite_eq_left h']
      split <;> norm_num
    rw [h',Nat.cast_ofNat]
    linarith
  have he : scaleAt x = 100 := by simp [scaleAt,h,h']
  rw [he,Nat.cast_ofNat]
  nlinarith

theorem polished_step (hs : Slope f L) (hl : 0 ≤ L) (h : sep x y ≤ 1)
    (ha : scaleAt x ≤ scaleAt y) :
    |polished f x-polished f y| ≤ (173/200+2)*L := by
  have he : polished f x-polished f y =
      -(173/20000)*(((scaleAt y:ℝ)-scaleAt x)*centered f x+(scaleAt y:ℝ)*(f y-f x)) := by
    unfold polished tint centered
    ring
  rw [he,abs_mul,abs_neg,abs_of_pos (by norm_num : (0:ℝ)<173/20000)]
  refine (mul_le_mul_of_nonneg_left (abs_add_le ..) (by norm_num : (0:ℝ) ≤ 173/20000)).trans ?_
  have hp : 0 ≤ (scaleAt y:ℝ)-scaleAt x := sub_nonneg.mpr (Nat.cast_le.mpr ha)
  rw [abs_mul,abs_mul,abs_of_nonneg hp,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) (scaleAt y)),abs_sub_comm (f y)]
  have h₁ := mul_le_mul_of_nonneg_left (focus_bound hs hl x) hp
  have h₂ := mul_le_mul_of_nonneg_left (near_cost hs hl h) (Nat.cast_nonneg (α:=ℝ) (scaleAt y))
  linarith only [hl,h₁,h₂,mul_le_mul_of_nonneg_right (scale_change x y) hl]

end QXY.Rings
