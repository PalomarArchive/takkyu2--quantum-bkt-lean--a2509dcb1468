module

public import QXY.Spread
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A deterministic preparation in the positive coherent direction. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Polar

open QXY.Ray QXY.Rough Matrix NormedSpace
variable {m n : ℕ} {σ τ : State m n} {i j : Digit m} {x : Site n} {a : Arc n} {S V : Finset (Site n)}

def wave (i : Digit m) := amplitude i / Real.sqrt (denom m)

theorem wave_nn (i : Digit m) : 0 ≤ wave i :=
  div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

theorem wave_mul (i j : Digit m) : wave i * wave j = coherent m i j := by
  rw [wave,wave,div_mul_div_comm,← sq (Real.sqrt _),Real.sq_sqrt (denom_positive _).le]
  rfl

theorem wave_total (m : ℕ) : ∑ i : Digit m, wave i * wave i = 1 := by
  simp only [wave_mul]
  exact coherent_trace m

def pin (m : ℕ) := Mixer.single (Matrix.of (fun i (_ : Digit m) => wave i) : LocalOp m)
  (fun i _ => wave_nn i)

def flatOp (m : ℕ) : LocalOp m := Matrix.of fun _ _ => 1

theorem pin_pull (A : LocalOp m) : (pin m).pull A = (coherent m*A).trace • flatOp m := by
  erw [pin,Mixer.single_pull]
  ext i j
  simp only [Matrix.mul_apply,transpose_apply,Matrix.of_apply,trace,diag_apply,
    Matrix.smul_apply,smul_eq_mul,flatOp,mul_one,Finset.sum_mul]
  refine sum_congr rfl fun k _ => sum_congr rfl fun l _ => ?_
  rw [← wave_mul]; ring

theorem pin_one (m : ℕ) : (pin m).input = flatOp m := by
  rw [Mixer.input,pin_pull,mul_one,coherent_trace,one_smul]

theorem pin_raise (m : ℕ) : (pin m).pull (plus m) = spin m • flatOp m := by
  rw [pin_pull,coherent_energy]

theorem pin_lower (m : ℕ) : (pin m).pull (plus m)ᵀ = spin m • flatOp m := by
  rw [pin_pull,← trace_transpose,transpose_mul,transpose_transpose,(coherent_sym m).eq,
    trace_mul_comm,coherent_energy]

theorem plus_small (i j : Digit m) : plus m i j ≤ cap m := by
  rw [plus,Matrix.of_apply]
  split
  · refine Real.sqrt_le_iff.mpr ⟨(cap_pos _).le,?_⟩
    unfold cap spin; nlinarith [sq_nonneg ((m:ℝ)-2*j.val)]
  exact (cap_pos _).le

theorem flat_rise (i j : Digit m) :
    (flatOp m * plus m) i j ≤ cap m := by
  rw [Matrix.mul_apply]
  simp only [flatOp,Matrix.of_apply,one_mul]
  apply unique_sum_le (cap_pos _).le _ (fun _ => plus_small ..)
  intro p q hp hq
  simp only [plus,Matrix.of_apply,ne_eq,ite_eq_right_iff,not_forall] at hp hq
  exact Fin.ext (hp.choose.trans hq.choose.symm)

theorem flat_fall (i j : Digit m) :
    (flatOp m * (plus m)ᵀ) i j ≤ cap m := by
  rw [Matrix.mul_apply]
  simp only [flatOp,Matrix.of_apply,one_mul,transpose_apply]
  apply unique_sum_le (cap_pos _).le _ (fun _ => plus_small ..)
  intro p q hp hq
  simp only [plus,Matrix.of_apply,ne_eq,ite_eq_right_iff,not_forall] at hp hq
  exact Fin.ext (Nat.add_right_cancel (hp.choose.symm.trans hq.choose))

end QXY.Polar
