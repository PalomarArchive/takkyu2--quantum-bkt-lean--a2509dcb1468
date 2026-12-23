module

public import QXY.Filters
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Controlling a product operation by the number of modified sites. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Polar

open QXY.Ray QXY.Rough Matrix NormedSpace
open scoped Matrix.Norms.Operator

namespace Mixer

variable {D X : Type} [Fintype D] [DecidableEq D] [Fintype X] [DecidableEq X]
  {r c : ℝ} {A B : Matrix D D ℝ} (K : Mixer D)

def single (T : Matrix D D ℝ) (h : PositiveEntries T) : Mixer D :=
  ⟨Unit,inferInstance,fun _ => T,fun _ => h⟩

omit [DecidableEq D] in
theorem single_pull {T : Matrix D D ℝ} (h : PositiveEntries T) (B : Matrix D D ℝ) :
    (single T h).pull B = Tᵀ * B * T := by
  change (∑ _ : Unit, Tᵀ * B * T) = _
  simp

def idle (D : Type) [DecidableEq D] : Mixer D := single 1 positive_one

theorem idle_pull (B : Matrix D D ℝ) : (idle D).pull B = B := by simp [idle,single_pull]
theorem idle_gain : (idle D).gain = 1 := by
  change (∑ _ : Unit, (1 : Matrix D D ℝ) * (1 : Matrix D D ℝ)ᵀ) = _
  simp
theorem idle_input : (idle D).input = 1 := idle_pull _

def menu (S : Finset X) (x : X) := if x ∈ S then K else idle D
def exhibit (S : Finset X) := plane (K.menu S)

theorem exhibit_pull (S : Finset X) (U : X → Matrix D D ℝ) :
    (K.exhibit S).pull (tensor U) = tensor (fun x => if x ∈ S then K.pull (U x) else U x) := by
  rw [exhibit,plane_pull]; congr 1; funext x
  by_cases hx : x ∈ S <;> simp [menu,hx,idle_pull]

theorem exhibit_input (S : Finset X) :
    (K.exhibit S).input = tensor (fun x => if x ∈ S then K.input else 1) := by
  rw [exhibit,plane_input]; congr 1; funext x
  by_cases hx : x ∈ S <;> simp [menu,hx,idle_input]

theorem exhibit_gain (S : Finset X) (h : Bound K.gain r) :
    Bound (K.exhibit S).gain (r^S.card) := by
  have h₁ := (K.exhibit S).gain_nn
  have h₂ : (K.exhibit S).gain.IsSymm := by
    rw [IsSymm,gain,transpose_sum]
    simp only [transpose_mul,transpose_transpose]
  have h₃ (σ : X → D) : ∑ τ, (K.exhibit S).gain σ τ ≤ r^S.card := by
    rw [exhibit,plane_gain]
    have he := Fintype.prod_sum fun x i => (K.menu S x).gain (σ x) i
    simp only [tensor,Matrix.of_apply,← he]
    rw [← prod_const,← prod_subset (subset_univ S) (f := fun x => ∑ i, (K.menu S x).gain (σ x) i)
      (fun x _ hx => by simp [menu,hx,idle_gain,Matrix.one_apply])]
    apply prod_le_prod₀ (fun x _ => sum_nonneg fun i _ => (K.menu S x).gain_nn _ _)
    intro x hx
    simpa only [menu,hx,ite_true] using h.2.1 (σ x)
  refine ⟨h₁,h₃,fun σ => ?_⟩
  change (∑ τ, (K.exhibit S).gainᵀ σ τ) ≤ _
  rw [h₂.eq]
  exact h₃ σ

theorem pull_smul (A : Matrix D D ℝ) (c : ℝ) : K.pull (c • A) = c • K.pull A := by
  simp [pull,Finset.smul_sum]

theorem pull_add (A B : Matrix D D ℝ) : K.pull (A+B) = K.pull A + K.pull B := by
  simp only [pull,mul_add,add_mul,sum_add_distrib]

omit [DecidableEq D] in
theorem pull_sum {Y : Type} (S : Finset Y) (H : Y → Matrix D D ℝ) :
    K.pull (∑ y ∈ S, H y) = ∑ y ∈ S, K.pull (H y) := by
  simp only [pull,Finset.sum_mul,Finset.mul_sum]
  exact sum_comm

def weight (A : Matrix D D ℝ) (c : ℝ) := (exp (c • A)*K.input).trace
def loss (A B : Matrix D D ℝ) (c : ℝ) :=
  (exp (c • A)*(K.input*A)).trace - (exp (c • A)*K.pull B).trace

theorem fee {R : ℝ} (ha : A.IsSymm) (hb : B.IsSymm) (hg : Bound K.gain R)
    (hc : 0 < c) (hr : R*(exp (c • B)).trace ≤ Real.exp (c*r)*K.weight A c) :
    -(r*K.weight A c) ≤ K.loss A B c := by
  have hf := K.bill (ha.smul c) (hb.smul c) hg (c*r)
  rw [pull_smul,Matrix.mul_smul,Matrix.mul_smul,Matrix.mul_smul,trace_smul,trace_smul,
    smul_eq_mul,smul_eq_mul,Real.exp_neg] at hf
  have he := hf.trans ((inv_mul_le_iff₀ (Real.exp_pos _)).mpr hr)
  apply le_of_mul_le_mul_left _ hc
  unfold loss weight at *
  linarith

end Mixer

end QXY.Polar
