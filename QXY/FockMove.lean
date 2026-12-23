module

public import QXY.NumberBlock
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Explicit matrix element of the true creation-annihilation product in every canonical sector. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Bose

open Matrix

variable {m n k : ℕ} {x y : Site n} {σ τ ρ : State m n}

def gain (x : Site n) (σ ρ : State m n) :=
  ∀ z, (σ z).val = (ρ z).val + (if z = x then 1 else 0)

def stepMove (x y : Site n) (σ τ : State m n) : Prop :=
  ∀ z, (σ z).val + (if z = y then 1 else 0) =
    (τ z).val + (if z = x then 1 else 0)

theorem create_entry (x : Site n) (σ ρ : State m n) :
    create m x σ ρ = if gain x σ ρ then Real.sqrt ((σ x).val:ℝ) else 0 := by
  have he : ((σ x).val = (ρ x).val+1 ∧ ∀ z, z ≠ x → σ z = ρ z) ↔ gain x σ ρ := by
    refine ⟨fun h z => ?_,fun h => ⟨by simpa using h x,fun z hz => Fin.ext (by simpa [hz] using h z)⟩⟩
    by_cases hz : z = x
    · subst z; simpa using h.1
    simp [hz,h.2 z hz]
  simp only [create,Matrix.of_apply,he]

theorem step_of_gain (h : gain x σ ρ) (g : gain y τ ρ) : stepMove x y σ τ := by
  intro z
  rw [h z,g z,add_right_comm]

theorem move_nonzero (h : move m x y σ τ ≠ 0) : stepMove x y σ τ ∧ 0 < (τ y).val := by
  rw [move,Matrix.mul_apply] at h
  obtain ⟨ρ,_,hr⟩ := exists_ne_zero_of_sum_ne_zero h
  rw [transpose_apply,create_entry,create_entry] at hr
  have hu : gain x σ ρ := by by_contra he; simp [he] at hr
  have hv : gain y τ ρ := by by_contra he; simp [he] at hr
  exact ⟨step_of_gain hu hv,by rw [hv y]; simp⟩

theorem move_entry (x y : Site n) (σ τ : State m n) :
    move m x y σ τ = if stepMove x y σ τ then
      Real.sqrt ((σ x).val:ℝ) * Real.sqrt ((τ y).val:ℝ) else 0 := by
  by_cases he : stepMove x y σ τ
  case neg =>
    rw [ite_eq_right he]
    exact not_ne_iff.mp fun h => he (move_nonzero h).1
  rw [ite_eq_left he]
  by_cases hy : 0 < (τ y).val
  case neg =>
    rw [not_ne_iff.mp (fun h : move m x y σ τ ≠ 0 => hy (move_nonzero h).2)]
    simp [Nat.eq_zero_of_not_pos hy]
  let ρ : State m n := fun z =>
    ⟨(τ z).val - (if z = y then 1 else 0),lt_of_le_of_lt (Nat.sub_le ..) (τ z).isLt⟩
  have hg : gain y τ ρ := by
    intro z
    by_cases h : z = y
    · subst z; simp [ρ,Nat.sub_add_cancel hy]
    simp [ρ,h]
  have hf : gain x σ ρ := by
    intro z
    have hh := he z
    rw [hg z,add_right_comm (ρ z).val] at hh
    exact Nat.add_right_cancel hh
  rw [move,Matrix.mul_apply,sum_eq_single_of_mem ρ (mem_univ _)]
  · rw [transpose_apply,create_entry,create_entry,ite_eq_left hf,ite_eq_left hg]
  intro u _ hu
  have hh : ¬gain x σ u := fun h => hu (funext fun z =>
    Fin.ext (Nat.add_right_cancel ((h z).symm.trans (hf z))))
  rw [create_entry,ite_eq_right hh,zero_mul]

theorem move_preserves (m : ℕ) (x y : Site n) : Preserves (move m x y) := by
  intro σ τ h
  apply not_ne_iff.mp
  intro hu
  have he := congrArg (fun g : Site n → ℕ => ∑ z, g z) (funext (move_nonzero hu).1)
  simp only [sum_add_distrib,sum_ite_eq',mem_univ,ite_true] at he
  exact h (Nat.add_right_cancel he)

theorem move_restricts (h : k ≤ m) (x y : Site n) : Restricts h (move m x y) (sectorMove k x y) := by
  intro σ τ
  simp only [move_entry,sectorMove,submatrix_apply]
  rfl

end QXY.Bose
