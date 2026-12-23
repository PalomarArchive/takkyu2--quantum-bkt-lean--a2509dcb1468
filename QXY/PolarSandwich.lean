module

public import QXY.PolarRow
public import QXY.PolarBoard
public import QXY.Join
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Insert the polar projector between equal short intervals. This restores symmetry for the row estimate. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Ray

open Matrix

variable {n m : ℕ} {p : Settings} {a c : ℝ}

def polarProj (m n : ℕ) := diagonal (fun σ : State m n => bit (AllFar σ))

def shield (m n : ℕ) (a : ℝ) :=
  evol m n a * polarProj m n * evol m n a

theorem shield_entry (m n : ℕ) (a : ℝ) (σ τ : State m n) :
    shield m n a σ τ = ∑ ρ, evol m n a σ ρ * bit (AllFar ρ) * evol m n a ρ τ := by
  rw [shield,Matrix.mul_apply,polarProj]
  simp only [mul_diagonal]

theorem shield_sym (m n : ℕ) (a : ℝ) : (shield m n a)ᵀ = shield m n a := by
  rw [shield,transpose_mul,transpose_mul,evol_symm,polarProj,diagonal_transpose,Matrix.mul_assoc]

theorem shield_row (hl : Large p m) (σ : State m n) :
    ∑ τ, shield m n (sliceTime p m) σ τ ≤ Real.exp (73/10*p.t*vol n) := by
  have hh := evol_nn (slice_pos p m).le m n
  rw [show 73/10*p.t*vol n = 4*p.t*vol n + 33/10*p.t*vol n by ring, Real.exp_add]
  simp only [shield_entry]
  rw [sum_comm]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (all_row p σ) (Real.exp_pos _).le)
  rw [sum_mul]
  refine sum_le_sum fun ρ _ => ?_
  rw [← mul_sum]
  by_cases he : AllFar ρ
  · rw [bit_true he,mul_one]
    exact mul_le_mul_of_nonneg_left (polar_row hl he) (hh σ ρ)
  rw [bit_false he,mul_zero,zero_mul]
  exact mul_nonneg (hh σ ρ) (Real.exp_pos _).le

theorem shield_bound (hl : Large p m) (n : ℕ) :
    Bound (shield m n (sliceTime p m)) (Real.exp (73/10*p.t*vol n)) := by
  have hh := evol_nn (slice_pos p m).le m n
  refine ⟨fun σ τ => ?_,shield_row hl,fun σ => ?_⟩
  · rw [shield_entry]
    exact sum_nonneg fun ρ _ => mul_nonneg (mul_nonneg (hh σ ρ) (bit_nn _)) (hh ρ τ)
  change ∑ τ, (shield m n (sliceTime p m))ᵀ σ τ ≤ _
  rw [shield_sym]; exact shield_row hl σ

theorem shield_trace (m n : ℕ) (a c : ℝ) :
    (evol m n (c-2*a) * shield m n a).trace =
      polarTrace m c (univ : Finset (Site n)) := by
  rw [shield,← Matrix.mul_assoc,← Matrix.mul_assoc,trace_mul_cycle,
    evol_mul,evol_mul,show a+(c-2*a+a)=c by ring]
  simp [polarTrace,polarProj,trace,Polar,AllFar]

theorem polar_slab (hl : Large p m) (n : ℕ) (c : ℝ) :
    polarTrace m c (univ : Finset (Site n)) ≤
      Real.exp (73/10*p.t*vol n) * part m n (c-2*sliceTime p m) := by
  rw [← shield_trace m n (sliceTime p m)]
  exact symmetric_insertion (shield_bound hl n) (gen_symm m (fun _ => rfl))

end QXY.Ray
