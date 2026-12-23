module

public import QXY.Gibbs
public import QXY.Isolate
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Charge an unbounded local insertion to one extra nonnegative hopping source. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Bose

open Matrix NormedSpace
open scoped Matrix.Norms.Operator

variable {I : Type} [Fintype I] [DecidableEq I] {A B : Matrix I I ℝ}

theorem Metz.exp_le (ha : Metz A) (h : EntryLE A B) : EntryLE (exp A) (exp B) := by
  obtain ⟨r,hp⟩ := ha.boost
  have he : EntryLE (A+r • (1:Mat I ℝ)) (B+r • (1:Mat I ℝ)) :=
    fun i j => add_le_add (h i j) le_rfl
  have hh := he.heat hp (fun i j => (hp i j).trans (he i j))
  rw [Matrix.exp_add_of_commute _ _ ((Commute.one_right _).smul_right _),
    Matrix.exp_add_of_commute _ _ ((Commute.one_right _).smul_right _),
    exp_scalar_r,Matrix.mul_smul,Matrix.mul_smul,mul_one,mul_one] at hh
  intro i j
  exact le_of_mul_le_mul_left (hh i j) (Real.exp_pos r)

theorem probe (ha : Metz A) (hb : PositiveEntries B) :
    (exp A * B).trace ≤ (exp (A+B)).trace := by
  let g (t : ℝ) := (exp (A+t • B)).trace
  have hd (t : ℝ) : HasDerivAt g (exp (A+t • B)*B).trace t :=
    pressure_deriv (by simpa only [one_smul] using!
      (((hasDerivAt_id' t).smul_const B).const_add A))
  have he : Differentiable ℝ g := fun t => (hd t).differentiableAt
  obtain ⟨t,ht,h⟩ := exists_deriv_eq_slope g zero_lt_one he.continuous.continuousOn
    he.differentiableOn
  rw [(hd t).deriv,sub_zero,div_one,show g 1 = (exp (A+B)).trace by simp [g],
    show g 0 = (exp A).trace by simp [g]] at h
  have hk : EntryLE A (A+t • B) := fun i j => le_add_of_nonneg_right (hb.smul ht.1.le i j)
  have hm : Metz (A+t • B) := fun i j e => (ha i j e).trans (hk i j)
  exact ((ha.exp_le hk).mul (.refl B) hm.heat hb).trace.trans
    (h.le.trans (sub_le_self _ ha.heat.trace))

theorem symmetric_bound [Nonempty I] (A : Matrix I I ℝ) :
    (exp A).trace ≤ (exp (symmPart A)).trace := by
  have he := QXY.Mark.chip_pair A A (by norm_num : (0:ℝ) ≤ 1) le_rfl
  simpa using he

omit [Fintype I] [DecidableEq I] in
theorem symm_add (A B : Matrix I I ℝ) : symmPart (A+B) = symmPart A + symmPart B := by
  rw [symmPart,symmPart,symmPart,transpose_add,smul_add,smul_add]; abel

omit [Fintype I] [DecidableEq I] in
theorem symm_smul (s : ℝ) (A : Matrix I I ℝ) : symmPart (s • A) = s • symmPart A := by
  rw [symmPart,symmPart,transpose_smul,smul_add,smul_comm,smul_comm (1/2:ℝ) s]

end QXY.Bose
