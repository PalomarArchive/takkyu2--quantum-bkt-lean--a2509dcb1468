module

public import QXY.FockMove
public import QXY.FockSum
public import QXY.GrandResponse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The real and threaded Hamiltonians preserve total number. Their exponentials stabilize block by block. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Bose

open Matrix NormedSpace

variable {k m n : ℕ}

theorem pressure_preserves (m n ν : ℕ) :
    Preserves (∑ x : Site n, well m ν x) := by
  intro σ τ he
  rw [Matrix.sum_apply]
  exact sum_eq_zero fun x _ => diagonal_apply_ne _ (fun e => he (congrArg count e))

theorem pressure_restricts (h : k ≤ m) (n ν : ℕ) :
    Restricts h (∑ x : Site n, well m ν x)
      ((∑ x : Site n, well k ν x).submatrix (Subtype.val : Sector n k → _)
        (Subtype.val : Sector n k → _)) := by
  intro σ τ
  simp only [Matrix.sum_apply,submatrix_apply,well,diagonal_apply,(inBox_inj h).eq_iff,
    Subtype.val_injective.eq_iff]
  rfl

theorem hamiltonian_preserves (m n ν : ℕ) : Preserves (hamiltonian m n ν) := by
  intro σ τ he
  rw [hamiltonian,Matrix.sub_apply,pressure_preserves _ _ _ σ τ he,Matrix.sum_apply,
    sum_eq_zero (fun a _ => move_preserves _ _ _ σ τ he),sub_zero]

theorem hamiltonian_restricts (h : k ≤ m) (n ν : ℕ) :
    Restricts h (hamiltonian m n ν) (sectorH n k ν) := by
  intro σ τ
  rw [sectorH,submatrix_apply,hamiltonian,hamiltonian,Matrix.sub_apply,Matrix.sub_apply,
    pressure_restricts h n ν σ τ,submatrix_apply]
  refine congrArg (_ - ·) ?_
  rw [Matrix.sum_apply,Matrix.sum_apply]
  exact sum_congr rfl fun _ _ => move_restricts h _ _ σ τ

theorem real_heat_restricts (h : k ≤ m) (n ν : ℕ) (β : ℝ) :
    Restricts h (exp (bath m n ν β)) (sectorHeat n k ν β) :=
  ((hamiltonian_restricts h n ν).smul (-β)).heat ((hamiltonian_preserves m n ν).smul _)

theorem threaded_preserves (m n ν : ℕ) (i : Bool) (θ : ℝ) :
    Preserves (threaded m n ν i θ) := by
  intro σ τ he
  rw [threaded,Matrix.sub_apply,Matrix.map_apply,pressure_preserves _ _ _ σ τ he,
    Complex.ofReal_zero,Matrix.sum_apply]
  refine (congrArg ((0:ℂ) - ·) (sum_eq_zero fun a _ => ?_)).trans (sub_zero _)
  rw [Matrix.smul_apply,Matrix.map_apply,move_preserves _ _ _ σ τ he,Complex.ofReal_zero,smul_zero]

theorem threaded_restricts (h : k ≤ m) (n ν : ℕ) (i : Bool) (θ : ℝ) :
    Restricts h (threaded m n ν i θ) (sectorTwist n k ν i θ) := by
  intro σ τ
  rw [sectorTwist,submatrix_apply,threaded,threaded,Matrix.sub_apply,Matrix.sub_apply,
    Matrix.map_apply,Matrix.map_apply,pressure_restricts h n ν σ τ,submatrix_apply]
  refine congrArg (_ - ·) ?_
  rw [Matrix.sum_apply,Matrix.sum_apply]
  refine sum_congr rfl fun a _ => ?_
  rw [Matrix.smul_apply,Matrix.smul_apply,Matrix.map_apply,Matrix.map_apply,
    move_restricts h _ _ σ τ]
  rfl

theorem angled_heat_restricts (h : k ≤ m) (n ν : ℕ) (β : ℝ) (i : Bool) (θ : ℝ) :
    Restricts h (exp ((-(β:ℂ)) • threaded m n ν i θ))
      (exp ((-(β:ℂ)) • sectorTwist n k ν i θ)) :=
  ((threaded_restricts h n ν i θ).smul _).heat ((threaded_preserves m n ν i θ).smul _)

end QXY.Bose
