module

public import QXY.Words
import Mathlib.Tactic.Ring

/-! Site tensors and exact factorization on disjoint sets, with unnormalized traces. -/

@[expose] public section
noncomputable section

open Classical Matrix NormedSpace Finset Filter Topology
open scoped Matrix.Norms.Operator

namespace QXY

variable {X D K : Type} [Fintype X] [DecidableEq X] [Fintype D] [DecidableEq D]

section
variable [CommSemiring K]

def tensor (A : X → Matrix D D K) : Matrix (X → D) (X → D) K :=
  Matrix.of fun σ τ => ∏ x, A x (σ x) (τ x)

omit [DecidableEq D] in
theorem tensor_mul (A B : X → Matrix D D K) :
    tensor A * tensor B = tensor (fun x => A x * B x) := by
  ext σ τ
  simp only [tensor, Matrix.mul_apply, Matrix.of_apply, ← prod_mul_distrib]
  exact (Fintype.prod_sum fun x b => A x (σ x) b * B x b (τ x)).symm

omit [DecidableEq X] [Fintype D] in
theorem tensor_one : tensor (fun _ : X => (1 : Matrix D D K)) = 1 := by
  ext σ τ
  by_cases h : σ = τ
  · subst τ; simp [tensor]
  obtain ⟨x,hx⟩ := Function.ne_iff.mp h
  rw [Matrix.one_apply_ne h, tensor, Matrix.of_apply]
  exact prod_eq_zero (mem_univ x) (Matrix.one_apply_ne hx)

omit [DecidableEq D] in
theorem tensor_trace (A : X → Matrix D D K) :
    (tensor A).trace = ∏ x, (A x).trace := by
  simp only [trace, tensor, diag_apply, Matrix.of_apply]
  exact (Fintype.prod_sum fun x b => A x b b).symm

omit [DecidableEq X] [Fintype D] [DecidableEq D] in
theorem tensor_transpose (A : X → Matrix D D K) :
    (tensor A)ᵀ = tensor (fun x => (A x)ᵀ) := rfl

def here (x : X) (A : Matrix D D K) (y : X) : Matrix D D K := if y = x then A else 1

omit [Fintype D] in
theorem tensor_here (x : X) (A : Matrix D D K) (σ τ : X → D) :
    tensor (here x A) σ τ = if ∀ y, y ≠ x → σ y = τ y then A (σ x) (τ x) else 0 := by
  rw [tensor, Matrix.of_apply]
  split
  · next h =>
    rw [prod_eq_single_of_mem x (mem_univ _)]
    · simp [here]
    · intro y _ he
      rw [here, ite_eq_right he, h y he, one_apply_eq]
  · next h =>
    obtain ⟨y,hy⟩ := not_forall.mp h
    obtain ⟨he,hs⟩ := not_imp.mp hy
    exact prod_eq_zero (mem_univ y) (by rw [here, ite_eq_right he, Matrix.one_apply_ne hs])

end

section
variable [RCLike K] {P Q : X → Prop} {A B : Matrix (X → D) (X → D) K}

def supportSpace (P : X → Prop) (D K : Type) [Fintype D] [DecidableEq D] [RCLike K] :
    Submodule K (Matrix (X → D) (X → D) K) :=
  Submodule.span K {M | ∃ t : X → Matrix D D K, (∀ x, ¬ P x → t x = 1) ∧ tensor t = M}

omit [DecidableEq X] in
theorem tensor_supported (t : X → Matrix D D K) (h : ∀ x, ¬ P x → t x = 1) :
    tensor t ∈ supportSpace P D K := Submodule.subset_span ⟨t,h,rfl⟩

omit [DecidableEq X] in
theorem supported_one (P : X → Prop) : (1 : Matrix (X → D) (X → D) K) ∈ supportSpace P D K := by
  rw [← tensor_one]
  exact tensor_supported _ fun _ _ => rfl

theorem supported_mul (ha : A ∈ supportSpace P D K) (hb : B ∈ supportSpace P D K) :
    A * B ∈ supportSpace P D K := by
  induction ha, hb using Submodule.span_induction₂ with
  | mem_mem x y hx hy =>
    obtain ⟨a,h,rfl⟩ := hx
    obtain ⟨b,g,rfl⟩ := hy
    rw [tensor_mul]
    exact tensor_supported _ fun i hi => by simp [h i hi, g i hi]
  | zero_left | zero_right => simp
  | add_left _ _ _ _ _ _ h g => rw [add_mul]; exact Submodule.add_mem _ h g
  | add_right _ _ _ _ _ _ h g => rw [mul_add]; exact Submodule.add_mem _ h g
  | smul_left _ _ _ _ _ h => rw [Matrix.smul_mul]; exact Submodule.smul_mem _ _ h
  | smul_right _ _ _ _ _ h => rw [Matrix.mul_smul]; exact Submodule.smul_mem _ _ h

theorem supported_exp (ha : A ∈ supportSpace P D K) : exp A ∈ supportSpace P D K := by
  have hp (l : ℕ) : A^l ∈ supportSpace P D K := by
    induction l with
    | zero => rw [pow_zero]; exact supported_one _
    | succ l ih => rw [pow_succ]; exact supported_mul ih ha
  have h := exp_series_hasSum_exp' (𝕂 := K) A
  apply (supportSpace P D K).isClosed_of_finiteDimensional.mem_of_tendsto h
  exact Eventually.of_forall fun _ => Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (hp l)

theorem separate (d : ∀ x, ¬ P x ∨ ¬ Q x)
    (ha : A ∈ supportSpace P D K) (hb : B ∈ supportSpace Q D K) :
    A * B = B * A ∧ (A*B).trace * (Fintype.card (X → D) : K) = A.trace * B.trace := by
  induction ha, hb using Submodule.span_induction₂ with
  | mem_mem x y hx hy =>
    obtain ⟨a,h,rfl⟩ := hx
    obtain ⟨b,g,rfl⟩ := hy
    constructor
    · rw [tensor_mul, tensor_mul]
      congr 1
      funext i
      rcases d i with hi|hi
      · simp [h i hi]
      · simp [g i hi]
    rw [tensor_mul, tensor_trace, tensor_trace, tensor_trace, Fintype.card_fun, Nat.cast_pow]
    rw [← card_univ (α := X), ← prod_const, ← prod_mul_distrib, ← prod_mul_distrib]
    refine prod_congr rfl fun i _ => ?_
    rcases d i with hi|hi
    · simp [h i hi, mul_comm]
    · simp [g i hi]
  | zero_left | zero_right => simp
  | add_left _ _ _ _ _ _ h g =>
    simp only [add_mul, mul_add, trace_add, h.1, g.1, true_and]
    have hh := h.2
    have gg := g.2
    rw [h.1] at hh
    rw [g.1] at gg
    rw [hh,gg]
  | add_right _ _ _ _ _ _ h g =>
    simp only [mul_add, add_mul, trace_add, h.1, g.1, true_and]
    have hh := h.2
    have gg := g.2
    rw [h.1] at hh
    rw [g.1] at gg
    rw [hh,gg]
  | smul_left _ _ _ _ _ h =>
    rw [Matrix.smul_mul, Matrix.mul_smul, trace_smul, trace_smul, smul_eq_mul, smul_eq_mul,
      mul_assoc, h.2, ← mul_assoc, h.1]
    exact ⟨rfl,rfl⟩
  | smul_right _ _ _ _ _ h =>
    rw [Matrix.smul_mul, Matrix.mul_smul, trace_smul, trace_smul, smul_eq_mul, smul_eq_mul,
      mul_assoc, h.2, mul_left_comm, h.1]
    exact ⟨rfl,rfl⟩

theorem split_trace (d : ∀ x, ¬ P x ∨ ¬ Q x)
    (ha : A ∈ supportSpace P D K) (hb : B ∈ supportSpace Q D K) :
    (exp (A+B)).trace * (Fintype.card (X → D) : K) = (exp A).trace * (exp B).trace := by
  rw [Matrix.exp_add_of_commute _ _ (separate d ha hb).1]
  exact (separate d (supported_exp ha) (supported_exp hb)).2

end
end QXY
