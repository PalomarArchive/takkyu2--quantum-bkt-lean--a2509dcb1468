module

public import QXY.SpinSquare
public import QXY.Particle
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Check the physical spin, including the two extremal weights. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY

open Matrix

variable {m n : ℕ}

theorem commutator_z (m : ℕ) (x : Site n) :
    vertical m x * raise m x - raise m x * vertical m x = raise m x := by
  ext σ τ
  rw [Matrix.sub_apply,vertical,diagonal_mul,mul_diagonal]
  by_cases h : raise m x σ τ = 0
  · rw [h,mul_zero,zero_mul,sub_zero]
  rw [(raise_cond h).1,Nat.cast_add,Nat.cast_one]
  ring

theorem commutator_pm (m : ℕ) (x : Site n) :
    raise m x * lower m x - lower m x * raise m x = (2:ℝ) • vertical m x := by
  rw [pm_diagonal,mp_diagonal,vertical]
  ext σ τ
  by_cases e : σ = τ
  · simp only [e,Matrix.sub_apply,diagonal_apply_eq,Matrix.smul_apply,smul_eq_mul,upDown,downUp,spin]
    ring
  simp [e]

theorem casimir (m : ℕ) (x : Site n) :
    (vertical m x)^2 + (1/2 : ℝ) • (raise m x * lower m x + lower m x * raise m x) =
    (spin m * (spin m + 1)) • (1 : Op m n) := by
  rw [pm_diagonal,mp_diagonal,vertical,sq,diagonal_mul_diagonal]
  ext σ τ
  by_cases e : σ = τ
  · simp [e,upDown,downUp,spin]
    ring
  simp [e]

theorem H_nonzero {J : ℝ} (hJ : 0 < J) (m n : ℕ) : H m n J ≠ 0 := by
  let a : Arc n := ((0,false),false)
  let σ := particle m (dst a)
  let τ := particle m (src a)
  have hp : 0 < ∑ e : Arc n, hop m e σ τ := by
    exact sum_pos' (fun e _ => hop_nn m e σ τ) ⟨a,mem_univ _,move_pos m _ _⟩
  intro hz
  have h := congrArg (fun A : Op m n => A σ τ) hz
  simp only [H,Matrix.smul_apply,smul_eq_mul,Matrix.sum_apply,Matrix.zero_apply] at h
  exact (mul_neg_of_neg_of_pos (neg_neg_of_pos hJ) hp).ne h

end QXY
