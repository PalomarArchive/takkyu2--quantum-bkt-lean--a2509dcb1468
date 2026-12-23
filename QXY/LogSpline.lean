module

public import QXY.Soft
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A continuous semiconvex extension of positive integer weights, used only at a finite set of shifts. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Ray

def tangent (a : ℤ → ℝ) (j : ℤ) (x : ℝ) :=
  a j + (x-j)*(a (j+1) - a j)

def polygon (a : ℤ → ℝ) (x : ℝ) := tangent a ⌊x⌋ x

def Increasing (a : ℤ → ℝ) := Monotone (fun k => a (k+1) - a k)

variable {a : ℤ → ℝ}

theorem support_node (h : Increasing a) (j k : ℤ) : tangent a j k ≤ a k := by
  refine Int.inductionOn' k j ?_ ?_ ?_
  · simp [tangent]
  · intro m hm ih
    have e : tangent a j (↑(m+1:ℤ)) = tangent a j m + (a (j+1)-a j) := by
      unfold tangent
      push_cast
      ring
    rw [e]
    exact le_trans (add_le_add ih (h hm)) (by linarith)
  intro m hm ih
  have e : tangent a j (↑(m-1:ℤ)) = tangent a j m - (a (j+1)-a j) := by
    unfold tangent
    push_cast
    ring
  rw [e]
  have hg : a (m-1+1)-a (m-1) ≤ a (j+1)-a j := h (show m-1 ≤ j by omega)
  rw [sub_add_cancel] at hg
  linarith

theorem support_line (h : Increasing a) (j : ℤ) (x : ℝ) : tangent a j x ≤ polygon a x := by
  let k := ⌊x⌋
  let t := x-k
  have ht : 0 ≤ t := sub_nonneg.mpr (Int.floor_le x)
  have hu : 0 ≤ 1-t := by
    dsimp only [t,k]
    linarith [Int.lt_floor_add_one x]
  have hb := add_le_add (mul_le_mul_of_nonneg_left (support_node h j k) hu)
    (mul_le_mul_of_nonneg_left (support_node h j (k+1)) ht)
  change tangent a j x ≤ tangent a k x
  unfold tangent at *
  unfold t at *
  push_cast at hb
  linarith

theorem polygon_convex (h : Increasing a) : ConvexOn ℝ Set.univ (polygon a) := by
  refine ⟨convex_univ,?_⟩
  intro x _ y _ u v hu hv he
  simp only [smul_eq_mul]
  let j := ⌊u*x+v*y⌋
  change tangent a j (u*x+v*y) ≤ _
  refine le_trans (le_of_eq ?_) (add_le_add
    (mul_le_mul_of_nonneg_left (support_line h j x) hu)
    (mul_le_mul_of_nonneg_left (support_line h j y) hv))
  unfold tangent
  have he' : v = 1-u := by linarith
  rw [he']
  ring

def interpolateLog (w : ℤ → ℝ) (x : ℝ) :=
  polygon (fun j => Real.log (w j) + softness*(j:ℝ)^2) x - softness*x^2

theorem interpolateLog_at (w : ℤ → ℝ) (j : ℤ) :
    interpolateLog w j = Real.log (w j) := by
  simp [interpolateLog,polygon,tangent]

def Gentle (w : ℤ → ℝ) := (∀ j, 0 < w j) ∧
  ∀ j, w j ^ 2 ≤ (1+softness)^2 * (w (j-1) * w (j+1))

theorem interpolateLog_soft {w : ℤ → ℝ} (h : Gentle w) : Soft (interpolateLog w) := by
  simp only [Soft,interpolateLog,sub_add_cancel]
  apply polygon_convex
  apply monotone_int_of_le_succ
  intro j
  have hl := Real.log_le_log (pow_pos (h.1 (j+1)) 2) (h.2 (j+1))
  have hp : 0 < 1+softness := by have := soft_pos; positivity
  rw [add_sub_cancel_right,Real.log_pow,Real.log_mul (pow_pos hp _).ne'
    (mul_pos (h.1 _) (h.1 _)).ne', Real.log_pow,Real.log_mul (h.1 _).ne' (h.1 _).ne'] at hl
  push_cast at hl ⊢
  linarith [Real.log_le_sub_one_of_pos hp]

end QXY.Ray
