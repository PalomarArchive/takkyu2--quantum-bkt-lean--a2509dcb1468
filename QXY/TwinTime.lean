module

public import QXY.ClockControl
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A count admissibility test gives the discrepancy bound in either orientation. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Mosaic

open QXY.Ray QXY.Pulse Real

variable {a b c d k l n i j r s : ℕ} {x y z t h u v q : ℝ}
open QXY.Mark
variable {I : Type} [Fintype I] {p l₀ b₀ : ℕ} {w : Slot d} {u₀ : Event I}

def compatible (k l : ℕ) := (k ≤ 16 ∧ l ≤ 16) ∨ k+l ≤ 26 ∨ k = 0 ∨ l = 0
def passes (s t : Slot d) := compatible s.1 t.1 ∧ timed s ∧ timed t

variable {w' : Slot d}

theorem passes_swap (h : passes w w') : passes w' w :=
  ⟨by have := h.1; unfold compatible at *; omega,h.2.2,h.2.1⟩

def err (a : I) (w : Slot d) (v : Event I) :=
  (earlier a w v:ℝ) - w.1*v.time

theorem raw_error (a b : I) (s t : Slot d) (ht : 0 ≤ u₀.time) (hu : u₀.time < 1)
    (hk : (s.1:ℝ) ≤ x) (hl : (t.1:ℝ) ≤ x) :
    |err a s u₀ - err b t u₀| ≤ x := by
  have hp : (earlier a s u₀:ℝ) ≤ s.1 := by exact_mod_cast earlier_le a s u₀
  have hq : (earlier b t u₀:ℝ) ≤ t.1 := by exact_mod_cast earlier_le b t u₀
  have h₁ := sub_nonneg.mpr hu.le
  unfold err
  rw [abs_le]
  constructor
  · linarith only [hq,Nat.cast_nonneg (α:=ℝ) (earlier a s u₀),
      mul_le_mul_of_nonneg_right hk ht,mul_le_mul_of_nonneg_right hl h₁]
  linarith only [hp,Nat.cast_nonneg (α:=ℝ) (earlier b t u₀),
    mul_le_mul_of_nonneg_right hl ht,mul_le_mul_of_nonneg_right hk h₁]

theorem large_error (hh : passes w w') (hk : 17 ≤ w.1)
    (a b : I) (ht : 0 ≤ u₀.time) (hu : u₀.time < 1) :
    |err a w u₀ - err b w' u₀| ≤ 16 := by
  have hl : centerCount w.1+w'.1 ≤ w.1 := by
    have he := hh.1
    unfold compatible at he
    unfold centerCount; omega
  have hn : (centerCount w.1:ℝ)+w'.1 ≤ w.1 := by exact_mod_cast hl
  obtain ⟨he,hf⟩ := both_ends a hh.2.1 hk ht hu
  have hp : (earlier b w' u₀:ℝ) ≤ w'.1 := by exact_mod_cast earlier_le b w' u₀
  unfold err
  rw [abs_le]
  constructor
  · linarith only [hp,hf,mul_le_mul_of_nonneg_right hn (sub_nonneg.mpr hu.le)]
  linarith only [he,Nat.cast_nonneg (α:=ℝ) (earlier b w' u₀),mul_le_mul_of_nonneg_right hn ht]

theorem twin_error (hh : passes w w') (a b : I) (ht : 0 ≤ u₀.time) (hu : u₀.time < 1) :
    |err a w u₀ - err b w' u₀| ≤ 16 := by
  rcases le_or_gt 17 w.1 with hk|hk
  · exact large_error hh hk a b ht hu
  rcases le_or_gt 17 w'.1 with hl|hl
  · rw [abs_sub_comm]; exact large_error (passes_swap hh) hl b a ht hu
  exact raw_error a b w w' ht hu (by exact_mod_cast (show w.1 ≤ 16 by omega))
    (by exact_mod_cast (show w'.1 ≤ 16 by omega))

end QXY.Mosaic
