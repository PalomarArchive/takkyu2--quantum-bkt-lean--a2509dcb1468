module

public import QXY.Target
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A scale sequence whose total distortion is bounded by eight fifths. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Rough

open QXY.Ray

def slopeCap (k : ℕ) : ℝ := 8/5-2/2^k

def modulus (k : ℕ) (i : Scale) := 2^k * i.r

def successor (k : ℕ) (i : Scale) : Scale :=
  ⟨5*modulus k i,slopeCap (k+1),2*(i.r+i.B)⟩

structure Stable (k : ℕ) (i : Scale) : Prop where
  large : 8 ≤ k
  radius : 32 ≤ i.r
  pad : 8*i.B ≤ i.r
  lower : 1 ≤ i.D
  upper : i.D ≤ slopeCap k

variable {i : Scale} {k : ℕ}

theorem Stable.factor (h : Stable k i) : 128*i.r ≤ modulus k i := by
  have ht : 2^7 ≤ 2^k := Nat.pow_le_pow_right (by decide) (by have := h.large; omega)
  exact Nat.mul_le_mul_right _ ht

theorem cap_limit (k : ℕ) : slopeCap k ≤ 8/5 := sub_le_self _ (by positivity)

theorem cap_add (k : ℕ) : slopeCap (k+1) = slopeCap k + 1/(2:ℝ)^k := by
  unfold slopeCap
  rw [pow_succ]
  field_simp
  ring

theorem Stable.next (h : Stable k i) : Stable (k+1) (successor k i) := by
  have h₁ := h.factor
  have h₂ := h.pad
  have h₃ := h.radius
  refine ⟨Nat.le_succ_of_le h.large,?_,?_,?_,le_rfl⟩
  · change 32 ≤ 5*modulus k i; omega
  · change 8*(2*(i.r+i.B)) ≤ 5*modulus k i; omega
  change 1 ≤ slopeCap (k+1)
  rw [cap_add]
  exact (h.lower.trans h.upper).trans (le_add_of_nonneg_right (by positivity))

theorem Stable.gap (h : Stable k i) :
    i.D * ((4*modulus k i:ℕ) + 1 : ℝ) ≤
      slopeCap (k+1) * (((4*modulus k i:ℕ)+1:ℝ) - (2*i.r+i.B)) := by
  have ht : i.D + 1/(2:ℝ)^k ≤ slopeCap (k+1) := by
    rw [cap_add]; exact add_le_add_left h.upper _
  have hb : 8*(i.B:ℝ) ≤ i.r := by exact_mod_cast h.pad
  have hm : 1/(2:ℝ)^k * ((4*modulus k i:ℕ)+1:ℝ) = 4*(i.r:ℝ)+1/(2:ℝ)^k := by
    unfold modulus
    push_cast
    field_simp
  have hp := mul_le_mul_of_nonneg_right ht
    (show 0 ≤ ((4*modulus k i:ℕ)+1:ℝ) by positivity)
  have he := mul_le_mul_of_nonneg_right (cap_limit (k+1))
    (show 0 ≤ 2*(i.r:ℝ)+i.B by positivity)
  linarith [show 0 ≤ 1/(2:ℝ)^k by positivity,Nat.cast_nonneg (α := ℝ) i.B]

def Stable.jump (h : Stable k i) : Jump i (successor k i) where
  d := 4 * modulus k i
  pos := zero_lt_one.trans_le h.lower
  inc := h.upper.trans (by
    change slopeCap k ≤ slopeCap (k+1)
    rw [cap_add]
    exact le_add_of_nonneg_right (by positivity))
  gap := h.gap
  pad := le_rfl
  cover := by
    change i.r + 4*modulus k i ≤ 5*modulus k i
    have := h.factor
    omega

end QXY.Rough
