module

public import QXY.Pinning
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Reading the phase and preparing its coherent state by grouping the number shifts. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Polar

open QXY.Ray QXY.Rough Matrix NormedSpace
variable {m n : ℕ} {σ τ : State m n} {i j : Digit m} {x : Site n} {a : Arc n} {S V : Finset (Site n)}
  {c : ℝ} {A : Op m n}

structure Tilt (m : ℕ) where
  y : Digit m → ℝ
  nn : ∀ j, 0 ≤ y j

namespace Tilt

variable (t : Tilt m)

abbrev Outcome (m : ℕ) := Fin (m*2+3)

def shift (i j : Digit m) : Outcome m := ⟨i.val+m+1-j.val,by omega⟩

theorem shift_eq (i j p q : Digit m) :
    shift i j = shift p q ↔ i.val+q.val = p.val+j.val := by
  rw [Fin.ext_iff]; unfold shift; simp only; omega

def active : Mixer (Digit m) where
  label := Outcome m
  cases := inferInstance
  apply k := Matrix.of fun i j => if k = shift i j then wave i * t.y j else 0
  nn k i j := by
    rw [Matrix.of_apply]
    split
    · exact mul_nonneg (wave_nn _) (t.nn _)
    exact le_rfl

def stay : Mixer (Digit m) := Mixer.single (diagonal t.y) (by
  intro i j; rw [Matrix.diagonal_apply]; split
  · exact t.nn _
  exact le_rfl)

theorem stay_input : t.stay.input = diagonal (fun j => t.y j ^ 2) := by
  rw [Mixer.input,stay,Mixer.single_pull,diagonal_transpose,mul_one,diagonal_mul_diagonal]
  simp [sq]

theorem active_input : t.active.input = diagonal (fun j => t.y j ^ 2) := by
  rw [Mixer.pull_one]
  ext i j
  rw [Matrix.sum_apply,Matrix.diagonal_apply]
  change (∑ k : Outcome m, ∑ p : Digit m,
    (if k = shift p i then wave p * t.y i else 0) *
    (if k = shift p j then wave p * t.y j else 0)) = _
  rw [sum_comm]
  simp only [ite_mul,zero_mul,Finset.sum_ite_eq',mem_univ,ite_true]
  split
  · next h =>
    subst j
    simp only [ite_true,mul_mul_mul_comm (wave _) (t.y i),← sum_mul,wave_total,one_mul,sq]
  next h =>
    refine sum_eq_zero fun p _ => ?_
    have he : shift p i ≠ shift p j := fun he => h (Fin.ext (Nat.add_left_cancel ((shift_eq ..).mp he).symm))
    simp [he]

theorem active_cell (J : LocalOp m) (i j : Digit m) : t.active.pull J i j =
    ∑ p : Digit m, ∑ q : Digit m, if shift q i = shift p j then
      coherent m p q * J q p * (t.y i*t.y j) else 0 := by
  rw [Mixer.pull,Matrix.sum_apply]
  change (∑ k : Outcome m, ∑ p : Digit m,
    (∑ q : Digit m, (if k = shift q i then wave q * t.y i else 0) * J q p) *
    (if k = shift p j then wave p * t.y j else 0)) = _
  simp only [Finset.sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun p _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun q _ => ?_
  simp only [ite_mul,zero_mul,Finset.sum_ite_eq',mem_univ,ite_true]
  split
  · rw [← wave_mul]; ring
  rw [mul_zero]

theorem active_plus (i j : Digit m) : t.active.pull (plus m) i j =
    if i.val = j.val+1 then spin m * (t.y i * t.y j) else 0 := by
  rw [active_cell,← coherent_energy m,trace]
  simp only [diag_apply,Matrix.mul_apply,Finset.sum_mul]
  split
  · next h =>
    refine sum_congr rfl fun p _ => sum_congr rfl fun q _ => ?_
    by_cases hq : q.val = p.val+1
    · rw [ite_eq_left ((shift_eq ..).mpr (by omega))]
    simp [plus,hq]
  next h =>
    refine sum_eq_zero fun p _ => sum_eq_zero fun q _ => ?_
    split
    · next hq =>
      rw [shift_eq] at hq
      simp [plus,show q.val ≠ p.val+1 by omega]
    rfl

theorem active_minus (i j : Digit m) : t.active.pull (plus m)ᵀ i j = t.active.pull (plus m) j i := by
  have h : t.active.pull (plus m)ᵀ = (t.active.pull (plus m))ᵀ := by
    rw [Mixer.pull,Mixer.pull,transpose_sum]
    simp only [transpose_mul,transpose_transpose,Matrix.mul_assoc]
  rw [h,transpose_apply]

end Tilt

end QXY.Polar
