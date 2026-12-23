module

public import QXY.Pressure
public import QXY.Ladder
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A quantitative cost for spatially inhomogeneous positive perturbations. -/

@[expose] public section
noncomputable section

open Classical Matrix NormedSpace Finset

namespace QXY

variable {I : Type} [Fintype I] {A : Matrix I I ℝ} {r s : ℝ}

theorem Bound.smul (h : Bound A r) (hs : 0 ≤ s) : Bound (s • A) (s * r) := by
  refine ⟨h.1.smul hs, fun i => ?_, fun i => ?_⟩
  · simp only [Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (h.2.1 i) hs
  · simp only [Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (h.2.2 i) hs

theorem Bound.sum {α : Type} {d : Finset α} {f : α → Matrix I I ℝ} {b : α → ℝ}
    (h : ∀ x ∈ d, Bound (f x) (b x)) : Bound (∑ x ∈ d, f x) (∑ x ∈ d, b x) := by
  refine ⟨PositiveEntries.sum (fun x hx => (h x hx).1), fun i => ?_, fun i => ?_⟩
  · simp only [Matrix.sum_apply]
    rw [sum_comm]
    exact sum_le_sum fun x hx => (h x hx).2.1 i
  · simp only [Matrix.sum_apply]
    rw [sum_comm]
    exact sum_le_sum fun x hx => (h x hx).2.2 i

variable {m n : ℕ} {w : Arc n → ℝ}

theorem gen_bound (m : ℕ) (hw : ∀ a, 0 ≤ w a) :
    Bound (gen m n w) ((∑ a, w a) * cap m ^ 2) := by
  rw [gen, Finset.sum_mul]
  exact Bound.sum (fun a _ => (pair_bound m (dst a) (src a)).smul (hw a))

theorem gen_transpose (m : ℕ) (w : Arc n → ℝ) :
    (gen m n w)ᵀ = gen m n (fun a => w (rev a)) := by
  rw [gen, gen, transpose_sum,
    ← sum_rev (fun a => w (rev a) • hop m a)]
  simp only [transpose_smul, hop_transpose, rev_rev]

theorem gen_symm (m : ℕ) (hw : ∀ a, w (rev a) = w a) : (gen m n w).IsSymm := by
  rw [IsSymm, gen_transpose]
  simp_rw [hw]

theorem gen_add (m : ℕ) (v w : Arc n → ℝ) :
    gen m n (fun a => v a + w a) = gen m n v + gen m n w := by
  simp only [gen, add_smul, sum_add_distrib]

theorem gen_scale (m : ℕ) (r : ℝ) (w : Arc n → ℝ) :
    r • gen m n w = gen m n (fun a => r * w a) := by
  simp only [gen, Finset.smul_sum, smul_smul]

theorem gen_cost (m n : ℕ) (J β : ℝ) {v : Arc n → ℝ}
    (h : ∀ a, β * J ≤ v a) (hs : ∀ a, v (rev a) = v a) :
    (exp (gen m n v)).trace ≤
      Real.exp ((∑ a, (v a - β * J)) * cap m ^ 2) * Z m n J β := by
  let w (a : Arc n) := v a - β * J
  have hw : ∀ a, w (rev a) = w a := by intro a; simp [w, hs]
  have hf : gen m n v = gen m n (fun _ => β * J) + gen m n w := by
    rw [← gen_add]
    simp [w]
  rw [hf, Z, heat_eq]
  exact pressure_cost (gen_symm m (fun _ => rfl)) (gen_symm m hw)
    (gen_bound m (fun a => sub_nonneg.mpr (h a)))

theorem gen_insertion (m n : ℕ) (J β : ℝ) {v : Arc n → ℝ} {B : Op m n}
    (h : ∀ a, β * J ≤ v a) (hs : ∀ a, v (rev a) = v a) (hB : Bound B r) (hr : 0 ≤ r) :
    (exp (gen m n v) * B).trace ≤
      r * (Real.exp ((∑ a, (v a - β * J)) * cap m ^ 2) * Z m n J β) :=
  (symmetric_insertion hB (gen_symm m hs)).trans
    (mul_le_mul_of_nonneg_left (gen_cost m n J β h hs) hr)

theorem G_cap {J β : ℝ} (hJ : 0 ≤ J) (hβ : 0 ≤ β) (m : ℕ) (x : Site n) :
    G m J β x ≤ cap m ^ 2 :=
  (div_le_iff₀ (Z_pos hJ hβ m n)).mpr
    (symmetric_insertion (pair_bound m 0 x) ((H_symm m n J).smul (-β)))

end QXY
