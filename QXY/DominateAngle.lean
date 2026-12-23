module

public import QXY.BlockHeat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! An entrywise diamagnetic inequality at arbitrary twist and arbitrary local ceiling. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Bose

open Matrix NormedSpace QXY.Ray

variable {n m ν : ℕ} {β : ℝ}

theorem heat_le {A : COp m n} {B : Op m n} (h : ∀ σ τ, ‖A σ τ‖ ≤ B σ τ)
    (σ τ : State m n) : ‖exp A σ τ‖ ≤ exp B σ τ := by
  have hg (l : ℕ) : ∀ σ τ, ‖(A^l) σ τ‖ ≤ (B^l) σ τ := by
    induction l with
    | zero =>
      intro ρ κ
      simp only [pow_zero,Matrix.one_apply]
      split <;> simp
    | succ l ih =>
      intro ρ κ
      rw [pow_succ,pow_succ,Matrix.mul_apply,Matrix.mul_apply]
      refine (norm_sum_le _ _).trans (sum_le_sum fun v _ => ?_)
      rw [norm_mul]
      exact mul_le_mul (ih ρ v) (h v κ) (norm_nonneg _) ((norm_nonneg _).trans (ih ρ v))
  refine (heat_entry A σ τ).norm_le_of_bounded (exp_entry_sum B σ τ) fun l => ?_
  rw [norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ (l.factorial:ℝ)⁻¹)]
  exact mul_le_mul_of_nonneg_left (hg l σ τ) (by positivity)

theorem wound_abs (m ν : ℕ) (i : Bool) (θ : ℝ) (a : Glyph n) (σ τ : State m n) :
    ‖wound m ν (room m ν) i θ a σ τ‖ =
      letter m ν (room m ν) (standard n) a σ τ := by
  have hh := letter_nn (high_self m ν) (standard_slots n) a σ τ
  rcases a with e|x
  · have he : ‖phase θ (cross i e)‖ = 1 := by simp [phase,Complex.norm_exp]
    rw [wound,Matrix.smul_apply,smul_eq_mul,norm_mul,he,one_mul,complexify_apply,
      Complex.norm_real,Real.norm_eq_abs]
    exact abs_of_nonneg hh
  rw [wound,complexify_apply,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hh]

theorem heat_diamagnetic (m ν : ℕ) (hb : 0 ≤ β) (i : Bool) (θ : ℝ) (σ τ : State m n) :
    ‖exp ((-(β:ℂ)) • threaded m n ν i θ) σ τ‖ ≤ exp (bath m n ν β) σ τ := by
  rw [wound_exp m n ν (room m ν),← field_standard,field_exp m ν (room m ν),
    Matrix.smul_apply,Matrix.smul_apply,smul_eq_mul,smul_eq_mul,norm_mul,Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_pos _).le]
  refine mul_le_mul_of_nonneg_left (heat_le (fun ρ κ => ?_) σ τ) (Real.exp_pos _).le
  rw [Matrix.smul_apply,Matrix.smul_apply,smul_eq_mul,smul_eq_mul,norm_mul,Complex.norm_real,
    Real.norm_of_nonneg hb,Matrix.sum_apply,counted,Matrix.sum_apply]
  refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans ?_) hb
  exact le_of_eq (sum_congr rfl fun a _ => by
    have he : liftRate (pureRate n) a = 1 := by cases a <;> rfl
    rw [wound_abs,he,one_smul])

end QXY.Bose
