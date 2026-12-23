module

public import QXY.Stable
public import QXY.Course
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Uniform energy and support checks for every scale from the eighth annulus count onward. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Rough

open QXY.Ray

variable {i : Scale} {k : ℕ}

def runWidth (i : Scale) := i.r + i.B + 2

theorem Stable.budget (h : Stable k i) : Budget i i.r (runWidth i) (8/5) := by
  have hi := h.upper.trans (cap_limit k)
  refine ⟨by unfold runWidth; omega,zero_lt_one.trans_le h.lower,hi,?_⟩
  have ht : 0 ≤ (i.r:ℝ)-1 := by
    have hb : 32 ≤ (i.r:ℝ) := by exact_mod_cast h.radius
    linarith
  unfold runWidth
  push_cast
  linarith [mul_le_mul_of_nonneg_right hi ht,Nat.cast_nonneg (α := ℝ) i.B]

theorem Stable.extent (h : Stable k i) :
    i.D*((stop k i.r (runWidth i):ℝ)-1)+i.B+1 < (↑(2*modulus k i:ℕ):ℝ) := by
  have h₁ : 16*runWidth i ≤ 19*i.r := by
    unfold runWidth
    have := h.pad
    have := h.radius
    omega
  have h₂ : 16*stop k i.r (runWidth i) ≤ 19*modulus k i := by
    have ht := Nat.mul_le_mul_left (2^k) h₁
    rw [mul_left_comm,mul_left_comm _ 19] at ht
    have hg := stop_formula k i.r (runWidth i)
    have hu : i.r ≤ runWidth i := by unfold runWidth; omega
    unfold modulus
    omega
  have he : 16*(stop k i.r (runWidth i):ℝ) ≤ 19*modulus k i := by exact_mod_cast h₂
  have hf : (128:ℝ)*i.r ≤ modulus k i := by exact_mod_cast h.factor
  have hr : (32:ℝ) ≤ i.r := by exact_mod_cast h.radius
  have hp : (8:ℝ)*i.B ≤ i.r := by exact_mod_cast h.pad
  rw [Nat.cast_mul,Nat.cast_ofNat]
  linarith [h.lower,mul_le_mul_of_nonneg_right (h.upper.trans (cap_limit k))
    (Nat.cast_nonneg (α := ℝ) (stop k i.r (runWidth i)))]

theorem stable_energy (hk : 8 ≤ k) :
    (3*(k:ℝ)+1)*(4*(8/5)^2) ≤ limitEnergy (2*k+10) * (k:ℝ)^2 := by
  unfold limitEnergy
  push_cast
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  have h : 8 ≤ (k:ℝ) := by exact_mod_cast hk
  nlinarith

end QXY.Rough
