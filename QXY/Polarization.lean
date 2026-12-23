module

public import QXY.MidAmp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The precise midpoint factors in a polarized jump. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Rough

open Matrix QXY.Ray

variable {m n : ℕ} {σ τ ρ : State m n} {x y : Site n}

def mz (j : Digit m) : ℝ := (j.val:ℝ)-spin m

def magnitude (σ : State m n) := ∑ x, mz (σ x)^2

def field (σ : State m n) := magnitude σ/(2*cap m)

theorem mz_bound (j : Digit m) : |mz j| ≤ spin m := by
  have h₁ : (j.val:ℝ) ≤ (m:ℝ)+1 := by exact_mod_cast (show j.val ≤ m+1 by omega)
  rw [mz,spin,abs_le]; constructor <;> linarith [Nat.cast_nonneg (α:=ℝ) j.val]

theorem level_change (h : raise m x σ τ ≠ 0) : mz (σ x) = mz (τ x) + 1 := by
  have he : ((σ x).val:ℝ) = (τ x).val + 1 := by exact_mod_cast (raise_cond h).1
  rw [mz,mz,he]; ring

theorem jump_change (h : raise m x σ τ ≠ 0) :
    magnitude σ - magnitude τ = 2*(mz (σ x)-1/2) := by
  rw [magnitude,magnitude,← sum_sub_distrib,sum_eq_single_of_mem x (mem_univ _)]
  · rw [level_change h]; ring
  exact fun y _ hy => by rw [(raise_cond h).2 y hy,sub_self]

theorem jump_size (h : raise m x σ τ ≠ 0) :
    (raise m x σ τ)^2 = (cap m)^2-(mz (σ x)-1/2)^2 := by
  have h₁ : ((τ x).val:ℝ) ≤ (m:ℝ)+1 :=
    by exact_mod_cast (show (τ x).val ≤ m+1 by omega)
  rw [level_change h,raise,Matrix.of_apply,ite_eq_left (raise_cond h),
    Real.sq_sqrt (mul_nonneg (by positivity) (sub_nonneg.mpr h₁))]
  unfold cap mz spin
  ring

def rowLoss (σ : State m n) (x y : Site n) :=
  cap m ^ 2 - ((mz (σ x)-1/2)^2 + (mz (σ y)+1/2)^2)/4

theorem loss_nn (σ : State m n) (x y : Site n) : 0 ≤ rowLoss σ x y := by
  have hx : (mz (σ x)-1/2)^2 ≤ cap m ^ 2 := by
    rw [sq_le_sq,abs_of_pos (cap_pos _),abs_le,cap]
    constructor <;> linarith [abs_le.mp (mz_bound (σ x))]
  have hy : (mz (σ y)+1/2)^2 ≤ cap m ^ 2 := by
    rw [sq_le_sq,abs_of_pos (cap_pos _),abs_le,cap]
    constructor <;> linarith [abs_le.mp (mz_bound (σ y))]
  unfold rowLoss
  nlinarith

theorem pair_boost (hxy : y ≠ x) (hx : raise m x σ ρ ≠ 0) (hy : raise m y τ ρ ≠ 0) :
    raise m x σ ρ * raise m y τ ρ * Real.cosh ((field σ - field τ)/2) ≤ rowLoss σ x y := by
  have he : mz (τ y)-1/2 = mz (σ y)+1/2 := by rw [level_change hy,(raise_cond hx).2 y hxy]; ring
  have hf : (field σ-field τ)/2 = ((mz (σ x)-1/2)-(mz (σ y)+1/2))/(2*cap m) := by
    rw [field,field,← sub_div,show magnitude σ-magnitude τ =
      (magnitude σ-magnitude ρ)-(magnitude τ-magnitude ρ) by ring,
      jump_change hx,jump_change hy,he]
    ring
  have hg := jump_size hy
  rw [he] at hg
  rw [hf]
  exact scaled_cost (cap_pos _) (jump_size hx) hg (raise_nn _ _ _ _) (raise_nn _ _ _ _)

end QXY.Rough
