module

public import QXY.Contraction
public import QXY.ProductLimit
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.Ring

/-! First-order consistency. Only the empty choice and a single occupied cut
contribute to the constant and linear terms. -/

@[expose] public section
noncomputable section

open Classical Matrix Finset Filter Topology
open scoped Matrix.Norms.Operator

namespace QXY

variable {D X I : Type} [Fintype D] [DecidableEq D] [Fintype X] [DecidableEq X] [Fintype I]

omit [DecidableEq D] in
theorem deriv_by_entries {A : ℝ → Mat D ℂ} {B : Mat D ℂ} {t : ℝ}
    (h : ∀ i j, HasDerivAt (fun r => A r i j) (B i j) t) : HasDerivAt A B t := by
  apply hasDerivAt_iff_tendsto_slope_zero.mpr
  exact tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j =>
    (h i j).tendsto_slope_zero

theorem deriv_parallel (V : X → Mat D ℂ) :
    HasDerivAt (fun t : ℝ => tensor (fun x => 1 + t • V x)) (∑ x, atSlot x (V x)) 0 := by
  apply deriv_by_entries
  intro σ τ
  let f (x : X) (t : ℝ) := (1 + t • V x : Mat D ℂ) (σ x) (τ x)
  have hd (x : X) : HasDerivAt (f x) (V x (σ x) (τ x)) 0 := by
    simpa only [one_smul] using! ((hasDerivAt_id' (0 : ℝ)).smul_const
      (V x (σ x) (τ x))).const_add ((1 : Mat D ℂ) (σ x) (τ x))
  have he := HasDerivAt.fun_finsetProd (u := univ) (fun x _ => hd x)
  rw [Matrix.sum_apply]
  convert! he using 1
  refine sum_congr rfl fun x _ => ?_
  change (∏ y, here x (V x) y (σ y) (τ y)) = _
  rw [← prod_erase_mul _ _ (mem_univ x),smul_eq_mul]
  congr 1
  · refine prod_congr rfl fun y hy => ?_
    simp [here,(mem_erase.mp hy).1,f]
  simp [here]

def picked (x : X) (i : I) (y : X) := if y = x then some i else none

def tickWeight (r : X → I → ℂ) (x : X) (i : Option I) (t : ℝ) : ℂ :=
  match i with
  | none => 1
  | some j => t • r x j

def tickSlope (r : X → I → ℂ) (x : X) (i : Option I) : ℂ :=
  match i with
  | none => 0
  | some j => r x j

def gas (r : X → I → ℂ) (A : (X → Option I) → Mat D ℂ) (t : ℝ) :=
  ∑ a, (∏ x, tickWeight r x (a x) t) • A a

omit [Fintype X] [DecidableEq X] [Fintype I] in
theorem tick_deriv (r : X → I → ℂ) (x : X) (i : Option I) :
    HasDerivAt (tickWeight r x i) (tickSlope r x i) 0 := by
  cases i
  · exact hasDerivAt_const _ _
  · simpa only [one_smul] using! (hasDerivAt_id' (0:ℝ)).smul_const (r x _)

omit [Fintype D] [DecidableEq D] in
theorem gas_zero (r : X → I → ℂ) (A : (X → Option I) → Mat D ℂ) :
    gas r A 0 = A (fun _ => none) := by
  rw [gas,sum_eq_single_of_mem (fun _ => none) (mem_univ _)]
  · simp [tickWeight]
  intro a _ ha
  obtain ⟨x,hx⟩ := Function.ne_iff.mp ha
  rw [prod_eq_zero (mem_univ x),zero_smul]
  cases h : a x with
  | none => exact (hx h).elim
  | some i => simp [tickWeight]

omit [Fintype D] [DecidableEq D] in
theorem tick_sum (r : X → I → ℂ) (A : (X → Option I) → Mat D ℂ) (x : X) :
    ∑ a : X → Option I, ((∏ y ∈ univ.erase x, tickWeight r y (a y) 0) • tickSlope r x (a x)) • A a =
      ∑ i, r x i • A (picked x i) := by
  let f (i : Option I) := Function.update (fun _ => none) x i
  have hf : Function.Injective f := by
    intro a b h
    simpa [f] using congrFun h x
  rw [← sum_subset (subset_univ (univ.image f)),sum_image hf.injOn,Fintype.sum_option]
  · have hp (i : Option I) : (∏ y ∈ univ.erase x, tickWeight r y (f i y) 0) = 1 :=
      prod_eq_one fun y hy => by simp [f,(mem_erase.mp hy).1,tickWeight]
    simp only [hp,one_smul, show ∀ i, f i x = i from fun i => Function.update_self ..,
      tickSlope,zero_smul,zero_add]
    refine sum_congr rfl fun i _ => ?_
    have he : f (some i) = picked x i := by funext y; by_cases h : y = x <;> simp [f,picked,h]
    rw [he]
  intro a _ ha
  have hn : a ≠ f (a x) := fun e => ha (e.symm ▸ mem_image_of_mem f (mem_univ (a x)))
  obtain ⟨y,hy⟩ := Function.ne_iff.mp hn
  have h : y ≠ x := by rintro rfl; simp [f] at hy
  rw [prod_eq_zero (mem_erase.mpr ⟨h,mem_univ _⟩),zero_smul,zero_smul]
  cases e : a y <;> simp_all only [f,Function.update_of_ne h,tickWeight,zero_smul,ne_eq,not_true_eq_false]

omit [DecidableEq D] in
theorem deriv_gas (r : X → I → ℂ) (A : (X → Option I) → Mat D ℂ) :
    HasDerivAt (gas r A) (∑ x, ∑ i, r x i • A (picked x i)) 0 := by
  have he := HasDerivAt.fun_sum (u := univ) (fun (a : X → Option I) _ =>
    (HasDerivAt.fun_finsetProd (u := univ) (fun x _ => tick_deriv r x (a x))).smul_const (A a))
  simp only [Finset.sum_smul] at he
  rw [sum_comm] at he
  simp_rw [tick_sum] at he
  exact he

end QXY
