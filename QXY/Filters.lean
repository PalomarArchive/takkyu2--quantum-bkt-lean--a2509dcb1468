module

public import QXY.HeatPair
public import QXY.ClassicalEnergy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Local real operations with finite outcomes, including the cost of their action on the identity. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Polar

open QXY.Ray QXY.Rough Matrix NormedSpace
open scoped Matrix.Norms.Operator

variable {I : Type} [Fintype I] [DecidableEq I] {A B : Matrix I I ℝ}

variable {D X : Type} [Fintype D] [DecidableEq D] [Fintype X] [DecidableEq X]

structure Mixer (D : Type) where
  label : Type
  cases : Fintype label
  apply : label → Matrix D D ℝ
  nn : ∀ k, PositiveEntries (apply k)

attribute [instance] Mixer.cases

namespace Mixer

variable (K : Mixer D)

def pull (A : Matrix D D ℝ) := ∑ k, (K.apply k)ᵀ * A * K.apply k
def gain := ∑ k, K.apply k * (K.apply k)ᵀ
def input := K.pull 1

omit [DecidableEq D] in
theorem gain_nn : PositiveEntries K.gain :=
  PositiveEntries.sum fun i _ => (K.nn i).mul (K.nn i).transpose

theorem input_nn : PositiveEntries K.input :=
  PositiveEntries.sum fun i _ => ((K.nn i).transpose.mul positive_one).mul (K.nn i)

omit [DecidableEq D] in
theorem gain_bound : ∃ R, 1 ≤ R ∧ Bound K.gain R := by
  let f (i : D) := ∑ j, K.gain i j
  let R := 1+∑ i, f i
  have hn (i : D) : 0 ≤ f i := sum_nonneg fun _ _ => K.gain_nn ..
  have hs : K.gain.IsSymm := by
    rw [IsSymm,gain,transpose_sum]
    simp only [transpose_mul,transpose_transpose]
  have hb (i : D) : f i ≤ R :=
    (single_le_sum (f := f) (fun j _ => hn j) (mem_univ i)).trans (le_add_of_nonneg_left zero_le_one)
  refine ⟨R,le_add_of_nonneg_right (sum_nonneg fun i _ => hn i),K.gain_nn,hb,fun i => ?_⟩
  change (∑ j, K.gainᵀ i j) ≤ _
  rw [hs.eq]
  exact hb i

theorem tilt {A B : Matrix D D ℝ} (ha : A.IsSymm) (hb : B.IsSymm) (r : ℝ) :
    (exp A * (K.pull B)).trace - (exp A * (K.input*A)).trace +
      (1-r)*(exp A * K.input).trace ≤ Real.exp (-r)*(exp B * K.gain).trace := by
  have h := sum_le_sum (s:=univ) fun k _ => compensated ha hb (K.apply k) r
  simpa only [input,pull,gain,mul_one,Finset.sum_mul,Finset.mul_sum,trace_sum,
    sum_sub_distrib,sum_add_distrib] using h

theorem bill {A B : Matrix D D ℝ} {R : ℝ} (ha : A.IsSymm) (hb : B.IsSymm)
    (h : Bound K.gain R) (r : ℝ) :
    (exp A * (K.pull B)).trace - (exp A * (K.input*A)).trace +
      (1-r)*(exp A * K.input).trace ≤ Real.exp (-r)*(R*(exp B).trace) :=
  (K.tilt ha hb _).trans (mul_le_mul_of_nonneg_left (symmetric_insertion h hb) (Real.exp_pos _).le)

theorem pull_one : K.input = ∑ k, (K.apply k)ᵀ * K.apply k := by simp [input,pull]

def plane (P : X → Mixer D) : Mixer (X → D) where
  label := ∀ x, (P x).label
  cases := inferInstance
  apply k := tensor fun x => (P x).apply (k x)
  nn k σ τ := prod_nonneg fun x _ => (P x).nn (k x) (σ x) (τ x)

omit [Fintype D] [DecidableEq D] in
theorem cross_sum {U : X → Type} [∀ x, Fintype (U x)] (G : ∀ x, U x → Matrix D D ℝ) :
    ∑ k : (∀ x, U x), tensor (fun x => G x (k x)) = tensor (fun x => ∑ i, G x i) := by
  ext σ τ
  simp only [Matrix.sum_apply,tensor,Matrix.of_apply]
  exact (Fintype.prod_sum fun x i => G x i (σ x) (τ x)).symm

omit [DecidableEq D] in
theorem plane_pull (P : X → Mixer D) (A : X → Matrix D D ℝ) :
    (plane P).pull (tensor A) = tensor (fun x => (P x).pull (A x)) := by
  simp only [pull,plane,tensor_transpose,tensor_mul]
  exact cross_sum (U := fun x => (P x).label) (fun x i => ((P x).apply i)ᵀ * A x * (P x).apply i)

omit [DecidableEq D] in
theorem plane_gain (P : X → Mixer D) :
    (plane P).gain = tensor (fun x => (P x).gain) := by
  simp only [gain,plane,tensor_transpose,tensor_mul]
  exact cross_sum (U := fun x => (P x).label) (fun x i => (P x).apply i * ((P x).apply i)ᵀ)

theorem plane_input (P : X → Mixer D) :
    (plane P).input = tensor (fun x => (P x).input) := by
  rw [input,← tensor_one,plane_pull]
  rfl

end Mixer

end QXY.Polar
