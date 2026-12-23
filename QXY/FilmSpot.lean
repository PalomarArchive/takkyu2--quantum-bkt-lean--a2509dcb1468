module

public import QXY.PixelSteps
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Use two natural coordinates for a signed center, in units of a sixteenth. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Mosaic

open QXY.Ray QXY.Pulse Real

variable {a b c d k l n i j r s : ℕ} {x y z t h u v q : ℝ}

open Window

def scale : ℕ := 10^36
theorem scale_pos : (0:ℝ) < scale := by unfold scale; positivity

structure Dot where
  d : ℕ
  p : ℕ
  r : ℕ
  a : ℕ

namespace Dot
variable (z : Dot)
def center := ((z.p:ℝ)-z.r)/16
def damp := width z.d
def mass := z.a / (scale:ℝ)
def light (x : ℝ) := z.mass * exp (-z.damp*(x-z.center)^2)
def mirror : Dot := ⟨z.d,z.r,z.p,z.a⟩
def Proper := 120 ≤ z.d ∧ z.d ≤ 580 ∧ 0 < z.a

theorem mirror_light (x : ℝ) : z.mirror.light x = z.light (-x) := by
  unfold light center mass damp mirror
  dsimp only
  rw [show x-((z.r:ℝ)-z.p)/16= -(-x-((z.p:ℝ)-z.r)/16) by ring,neg_sq]

theorem mass_nn : 0 ≤ z.mass := by unfold mass; positivity
theorem light_nn (x : ℝ) : 0 ≤ z.light x := mul_nonneg z.mass_nn (exp_pos _).le

theorem damp_pos (h : z.Proper) : 0 < z.damp := width_pos (lt_of_lt_of_le (by decide) h.1)
theorem damp_le (h : z.Proper) : z.damp ≤ 58/100 := by
  have h' : (z.d:ℝ) ≤ 580 := by exact_mod_cast h.2.1
  unfold damp width; linarith

def rangeAt (k : ℕ) := k+z.r-z.p+(z.p-(k+z.r))
def atGrid (k : ℕ) := (grid z.d (z.rangeAt k)).1

theorem locate (k : ℕ) : (z.rangeAt k:ℝ)/16 = |k/16-z.center| := by
  unfold rangeAt center
  rcases le_total z.p (k+z.r) with h|h
  · have h₁ : (z.p:ℝ) ≤ k+z.r := by exact_mod_cast h
    rw [Nat.sub_eq_zero_of_le h,Nat.add_zero,Nat.cast_sub h,Nat.cast_add,
      abs_of_nonneg (by linarith)]
    ring
  have h₁ : (k:ℝ)+z.r ≤ z.p := by exact_mod_cast h
  rw [Nat.sub_eq_zero_of_le h,Nat.zero_add,Nat.cast_sub h,Nat.cast_add,abs_of_nonpos (by linarith)]
  ring

theorem grid_exp (k : ℕ) : (z.atGrid k).Holds (exp (-z.damp*(k/16-z.center)^2)) := by
  have h := grid_holds z.d (z.rangeAt k)
  rw [locate,sq_abs] at h
  exact h

end Dot

end QXY.Mosaic
