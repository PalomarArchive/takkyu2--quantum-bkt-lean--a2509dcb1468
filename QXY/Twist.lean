module

public import QXY.Ladder
import Mathlib.Analysis.Complex.Order
import Mathlib.Tactic.Ring
import Mathlib.LinearAlgebra.Matrix.PosDef

/-! Self-adjointness and strict positivity at every real seam angle. -/

@[expose] public section
noncomputable section

open Classical Finset Matrix NormedSpace
open scoped Matrix ComplexConjugate ComplexOrder

namespace QXY

variable {n : ℕ}

def phase (θ : ℝ) (z : ℤ) : ℂ := Complex.exp (θ * (z : ℂ) * Complex.I)

theorem phase_neg (θ : ℝ) (z : ℤ) : phase θ (-z) = conj (phase θ z) := by
  simp [phase, ← Complex.exp_conj]

theorem phase_add (θ : ℝ) (r s : ℤ) : phase θ (r + s) = phase θ r * phase θ s := by
  rw [phase, phase, phase, Int.cast_add, mul_add, add_mul, Complex.exp_add]

theorem phase_re (θ : ℝ) (z : ℤ) : (phase θ z).re = Real.cos (θ * z) := by
  simpa [phase] using Complex.exp_ofReal_mul_I_re (θ * z)

theorem real_conjTranspose {I : Type} (A : Matrix I I ℝ) :
    (A.map Complex.ofReal)ᴴ = Aᵀ.map Complex.ofReal := by
  ext i j
  simp

theorem twistedH_self (m n : ℕ) (J : ℝ) (i : Bool) (θ : ℝ) :
    (twistedH m n J i θ).IsHermitian := by
  let f (a : Arc n) := phase θ (cross i a) • (hop m a).map Complex.ofReal
  have h (a : Arc n) : (f a)ᴴ = f (rev a) := by
    unfold f
    rw [conjTranspose_smul, real_conjTranspose, hop_transpose,
      cross_rev, phase_neg, Complex.star_def]
  change IsHermitian ((-(J : ℂ)) • ∑ a, f a)
  apply IsHermitian.smul _ (by simp [IsSelfAdjoint])
  rw [Matrix.IsHermitian, conjTranspose_sum]
  simp_rw [h]
  exact sum_rev _

theorem exp_hermitian_strict {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    {A : Matrix I I ℂ} (h : A.IsHermitian) :
    0 < (exp A).trace.re ∧ (exp A).trace.im = 0 := by
  let B := (1 / 2 : ℂ) • A
  have hb : B.IsHermitian := h.smul (by simp [IsSelfAdjoint])
  have he : B + B = A := by
    rw [show B = (1 / 2 : ℂ) • A from rfl, ← add_smul, show (1 / 2 : ℂ) + 1 / 2 = 1 by ring, one_smul]
  have hm : (exp A).PosDef := by
    have hp := PosDef.conjTranspose_mul_self (exp B)
      (Matrix.mulVec_injective_of_isUnit (Matrix.isUnit_exp B))
    rw [hb.exp.eq, ← Matrix.exp_add_of_commute _ _ (Commute.refl _), he] at hp
    exact hp
  exact ⟨(Complex.pos_iff.mp hm.trace_pos).1, (Complex.pos_iff.mp hm.trace_pos).2.symm⟩

theorem twistedZ_pos (m n : ℕ) (J β : ℝ) (i : Bool) (θ : ℝ) :
    0 < twistedZ m n J β i θ :=
  (exp_hermitian_strict ((twistedH_self m n J i θ).smul
    (k := -(β : ℂ)) (by simp [IsSelfAdjoint]))).1

theorem twistedZ_complex (m n : ℕ) (J β : ℝ) (i : Bool) (θ : ℝ) :
    (twistedZ m n J β i θ : ℂ) =
      (exp ((-(β : ℂ)) • twistedH m n J i θ)).trace := by
  have him := (exp_hermitian_strict ((twistedH_self m n J i θ).smul
    (k := -(β : ℂ)) (by simp [IsSelfAdjoint]))).2
  exact Complex.ext rfl him.symm

end QXY
