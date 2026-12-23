module

public import QXY.Translate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Quantitative costs for the reset channel and the two channels constructed from a diagonal tilt. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Polar

open Matrix QXY.Ray QXY.Rough

variable {D : Type} [Fintype D] [DecidableEq D] {m : ℕ} {i j : Digit m} {R : ℝ}

theorem gain_trace (K : Mixer D) : K.gain.trace = K.input.trace := by
  rw [Mixer.gain,Mixer.pull_one,trace_sum,trace_sum]
  exact sum_congr rfl fun k _ => trace_mul_comm ..

theorem self_gain (K : Mixer D) (i : D) : K.gain i i ≤ K.input.trace := by
  rw [← gain_trace,trace]
  exact single_le_sum (f:=fun i => K.gain i i) (fun _ _ => K.gain_nn ..) (mem_univ i)

theorem entry_gain (K : Mixer D) (i j : D) : K.gain i j ≤ K.input.trace := by
  have he : 2 * K.gain i j ≤ K.gain i i + K.gain j j := by
    rw [Mixer.gain,Matrix.sum_apply,Matrix.sum_apply,Matrix.sum_apply,Finset.mul_sum,← sum_add_distrib]
    refine sum_le_sum fun k _ => ?_
    simp only [Matrix.mul_apply,transpose_apply,Finset.mul_sum,← sum_add_distrib]
    exact sum_le_sum fun p _ => by linarith [sq_nonneg (K.apply k i p-K.apply k j p)]
  linarith only [he,self_gain K i,self_gain K j]

theorem gain_size (K : Mixer D) : Bound K.gain (Fintype.card D * K.input.trace) := by
  refine ⟨K.gain_nn,fun i => ?_,fun i => ?_⟩
  · simpa using sum_le_sum (s:=univ) fun j _ => entry_gain K i j
  simpa using sum_le_sum (s:=univ) fun j _ => entry_gain K j i

theorem gain_diagonal (K : Mixer D) (h : ∀ i j, i ≠ j → K.gain i j = 0) :
    Bound K.gain K.input.trace := by
  refine ⟨K.gain_nn,fun i => ?_,fun i => ?_⟩
  · rw [sum_eq_single_of_mem i (mem_univ i) (fun j _ hj => h i j hj.symm)]
    exact self_gain K i
  rw [sum_eq_single_of_mem i (mem_univ i) (fun j _ hj => h j i hj)]
  exact self_gain K i

namespace Tilt

variable {t : Tilt m}

theorem active_orthogonal (t : Tilt m) (i j : Digit m) (h : i ≠ j) :
    t.active.gain i j = 0 := by
  rw [Mixer.gain,Matrix.sum_apply]
  change (∑ k : Outcome m, ∑ p : Digit m,
    (if k = shift i p then wave i * t.y p else 0) *
    (if k = shift j p then wave j * t.y p else 0)) = _
  rw [sum_comm]
  simp only [ite_mul,zero_mul,Finset.sum_ite_eq',mem_univ,ite_true]
  refine sum_eq_zero fun p _ => ?_
  have he : shift i p ≠ shift j p := fun he => h (Fin.ext (Nat.add_right_cancel ((shift_eq ..).mp he)))
  rw [ite_eq_right he,mul_zero]

theorem active_bound (ht : ∀ i, t.y i ^ 2 ≤ R) :
    Bound t.active.gain (2*cap m*R) := by
  refine (gain_diagonal _ (t.active_orthogonal)).mono ?_
  rw [active_input,trace_diagonal]
  refine (sum_le_sum (fun i _ => ht i)).trans_eq ?_
  rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin,cap_twice]
  push_cast
  rfl

theorem stay_bound (ht : ∀ i, t.y i ^ 2 ≤ R) :
    Bound t.stay.gain (2*cap m*(2*cap m*R)) := by
  refine (gain_size _).mono ?_
  rw [stay_input,trace_diagonal]
  have hh : (Fintype.card (Digit m):ℝ) = 2*cap m := by
    rw [Fintype.card_fin,cap_twice]
    push_cast
    rfl
  rw [hh]
  have hp := cap_pos m
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact (sum_le_sum (fun i _ => ht i)).trans_eq (by rw [sum_const,nsmul_eq_mul,card_univ,hh])

theorem pin_bound (m : ℕ) : Bound (pin m).gain ((2*cap m)^2) := by
  refine (gain_size _).mono ?_
  simp [pin_one,trace,flatOp,cap_twice,sq,Digit]

end Tilt

end QXY.Polar
