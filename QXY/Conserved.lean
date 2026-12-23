module

public import QXY.Ginibre
public import QXY.Charge
import Mathlib.Tactic.Linarith

/-! Real time-ordered traces and exact charge selection. -/

@[expose] public section
noncomputable section

open Classical Matrix Finset NormedSpace

namespace QXY

variable {m n : ℕ} {c d : ℝ} {a b : ℤ} {A B : Op m n}

def grading (m n : ℕ) : State m n → ℤ := charge (fun _ => (1:ℤ))

theorem raise_grade (m : ℕ) (x : Site n) : Shift (grading m n) (raise m x) 1 :=
  raise_shift m (fun _ => (1:ℤ)) x

theorem lower_grade (m : ℕ) (x : Site n) : Shift (grading m n) (lower m x) (-1) :=
  (raise_grade m x).transpose

theorem kinetic_grade (m n : ℕ) (c : ℝ) : Shift (grading m n) (kinetic m n c) 0 := by
  intro i j h
  rw [kinetic,gen,Matrix.sum_apply] at h
  obtain ⟨e,_,he⟩ := exists_ne_zero_of_sum_ne_zero h
  have he' := (mul_ne_zero_iff.mp (show c * hop m e i j ≠ 0 from he)).2
  simpa only [grading,gradient,sub_self] using hop_shift m (fun _ => (1:ℤ)) e i j he'

theorem Shift.exp_zero {I : Type} [Fintype I] [DecidableEq I]
    {v : I → ℤ} {M : Mat I ℝ} (h : Shift v M 0) : Shift v (exp M) 0 := by
  have hp (l : ℕ) : Shift v (M^l) 0 := by
    induction l with
    | zero => rw [pow_zero]; exact shift_one v
    | succ l ih => rw [pow_succ]; exact ih.mul h
  intro i j he
  by_contra hn
  have hz (l : ℕ) : (M^l) i j = 0 := not_ne_iff.mp (mt (hp l i j) hn)
  exact he (by simpa only [hz,mul_zero,tsum_zero] using (exp_entry_sum M i j).tsum_eq.symm)

theorem evol_grade (m n : ℕ) (c : ℝ) : Shift (grading m n) (evol m n c) 0 :=
  (kinetic_grade m n c).exp_zero

theorem time_zero (c d : ℝ) (ha : Shift (grading m n) A a)
    (hb : Shift (grading m n) B b) (he : a+b ≠ 0) : timeTrace c d A B = 0 := by
  by_contra hn
  have ht := ((((evol_grade m n c).mul ha).mul (evol_grade m n d)).mul hb).closed hn
  omega

theorem evol_nn (hc : 0 ≤ c) (m n : ℕ) : PositiveEntries (evol m n c) :=
  (gen_nn (fun _ => hc) m).heat

theorem sx_nn (m : ℕ) (x : Site n) : PositiveEntries (sx m x) :=
  (raise_nn m x).add (raise_nn m x).transpose

theorem time_nn (hc : 0 ≤ c) (hd : 0 ≤ d) (ha : PositiveEntries A) (hb : PositiveEntries B) :
    0 ≤ timeTrace c d A B :=
  ((((evol_nn hc m n).mul ha).mul (evol_nn hd m n)).mul hb).trace

theorem sr_time (c d : ℝ) (m : ℕ) (x y : Site n) :
    timeTrace c d (sr m x) (sr m y) = -timeTrace c d (sx m x) (sx m y) := by
  have h₁ := time_zero c d (raise_grade m x) (raise_grade m y) (by decide)
  have h₂ := time_zero c d (lower_grade m x) (lower_grade m y) (by decide)
  simp only [sx,sr,timeTrace,fourTrace,add_mul,mul_add,sub_mul,mul_sub,trace_sub,trace_add] at *
  linarith only [h₁,h₂]

theorem time_add_left (c d : ℝ) (A B C : Op m n) :
    timeTrace c d (A+B) C = timeTrace c d A C + timeTrace c d B C := by
  simp only [timeTrace,fourTrace,mul_add,add_mul,trace_add]

theorem time_add_right (c d : ℝ) (A B C : Op m n) :
    timeTrace c d A (B+C) = timeTrace c d A B + timeTrace c d A C := by
  simp only [timeTrace,fourTrace,mul_add,trace_add]

theorem time_sub_left (c d : ℝ) (A B C : Op m n) :
    timeTrace c d (A-B) C = timeTrace c d A C - timeTrace c d B C := by
  simp only [timeTrace,fourTrace,mul_sub,sub_mul,trace_sub]

theorem time_sub_right (c d : ℝ) (A B C : Op m n) :
    timeTrace c d A (B-C) = timeTrace c d A B - timeTrace c d A C := by
  simp only [timeTrace,fourTrace,mul_sub,trace_sub]

theorem time_cycle (c d : ℝ) (A B : Op m n) :
    timeTrace c d A B = timeTrace d c B A := by
  rw [timeTrace,fourTrace,Matrix.mul_assoc (evol _ _ _ * A),trace_mul_comm]
  simp only [timeTrace,fourTrace,Matrix.mul_assoc]

end QXY
