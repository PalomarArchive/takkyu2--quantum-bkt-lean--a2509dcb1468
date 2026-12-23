module

public import QXY.Geometry
public import QXY.Positive
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Spin amplitudes, matrix elements, and the zero-angle trace. -/

@[expose] public section
noncomputable section

open Classical Finset Matrix NormedSpace

namespace QXY

variable {m n : ℕ} {J β : ℝ}

def cap (m : ℕ) : ℝ := spin m + 1 / 2

theorem cap_pos (m : ℕ) : 0 < cap m := by unfold cap spin; positivity

theorem unique_sum_le {I : Type} [Fintype I] {f : I → ℝ} {s : ℝ}
    (hs : 0 ≤ s) (hu : ∀ i j, f i ≠ 0 → f j ≠ 0 → i = j)
    (hf : ∀ i, f i ≤ s) : ∑ i, f i ≤ s := by
  by_cases h : ∀ i, f i = 0
  · simpa [h] using hs
  obtain ⟨i, hi⟩ := not_forall.mp h
  rw [sum_eq_single_of_mem i (mem_univ _) (fun j _ hj => by
    by_contra hne
    exact hj (hu j i hne hi))]
  exact hf i

theorem raise_cond {x : Site n} {σ τ : State m n} (h : raise m x σ τ ≠ 0) :
    (σ x).val = (τ x).val + 1 ∧ ∀ y, y ≠ x → σ y = τ y := by
  by_contra hc
  exact h (by rw [raise, Matrix.of_apply, ite_eq_right hc])

theorem raise_sameRow {x : Site n} {σ τ τ' : State m n}
    (h : raise m x σ τ ≠ 0) (k : raise m x σ τ' ≠ 0) : τ = τ' := by
  obtain ⟨u, v⟩ := raise_cond h
  obtain ⟨w, z⟩ := raise_cond k
  funext y
  by_cases hy : y = x
  · subst y; exact Fin.ext (by omega)
  · exact (v y hy).symm.trans (z y hy)

theorem raise_sameCol {x : Site n} {σ σ' τ : State m n}
    (h : raise m x σ τ ≠ 0) (k : raise m x σ' τ ≠ 0) : σ = σ' := by
  obtain ⟨u, v⟩ := raise_cond h
  obtain ⟨w, z⟩ := raise_cond k
  funext y
  by_cases hy : y = x
  · subst y; exact Fin.ext (u.trans w.symm)
  · exact (v y hy).trans (z y hy).symm

theorem raise_nn (m : ℕ) (x : Site n) : PositiveEntries (raise m x) := by
  intro σ τ
  rw [raise, Matrix.of_apply]
  split
  · exact Real.sqrt_nonneg _
  · exact le_rfl

theorem raise_le (x : Site n) (σ τ : State m n) : raise m x σ τ ≤ cap m := by
  rw [raise, Matrix.of_apply]
  split
  · apply Real.sqrt_le_iff.mpr
    refine ⟨(cap_pos _).le, ?_⟩
    unfold cap spin
    nlinarith [sq_nonneg ((m : ℝ) / 2 - (τ x).val)]
  · exact (cap_pos _).le

theorem raise_bound (m : ℕ) (x : Site n) : Bound (raise m x) (cap m) :=
  ⟨raise_nn _ _,
    fun i => unique_sum_le (cap_pos m).le (fun _ _ => raise_sameRow) (raise_le x i),
    fun j => unique_sum_le (cap_pos m).le (fun _ _ => raise_sameCol) (fun i => raise_le x i j)⟩

theorem pair_bound (m : ℕ) (x y : Site n) : Bound (pair m x y) (cap m ^ 2) := by
  rw [sq]
  exact (raise_bound m x).mul (raise_bound m y).transpose (cap_pos _).le (cap_pos _).le

theorem pair_nn (m : ℕ) (x y : Site n) : PositiveEntries (pair m x y) :=
  (pair_bound m x y).1

theorem hop_nn (m : ℕ) (a : Arc n) : PositiveEntries (hop m a) := pair_nn m (dst a) (src a)

theorem pair_transpose (m : ℕ) (x y : Site n) : (pair m x y)ᵀ = pair m y x := by
  rw [pair, lower, transpose_mul, transpose_transpose]
  rfl

theorem hop_transpose (m : ℕ) (a : Arc n) : (hop m a)ᵀ = hop m (rev a) := by
  rw [hop, pair_transpose, hop, src_rev, dst_rev]

theorem sum_rev {α : Type} [AddCommMonoid α] (f : Arc n → α) :
    ∑ a, f (rev a) = ∑ a, f a :=
  Equiv.sum_comp (Function.Involutive.toPerm rev (fun a => rev_rev a)) f

theorem H_symm (m n : ℕ) (J : ℝ) : (H m n J).IsSymm := by
  unfold H
  apply IsSymm.smul
  rw [Matrix.IsSymm, transpose_sum]
  simp only [hop_transpose]
  exact sum_rev _

theorem H_bonds (m n : ℕ) (J : ℝ) :
    H m n J = (-J) • ∑ e : Bond n, (pair m (tip e) e.1 + pair m e.1 (tip e)) := by
  rw [H, Fintype.sum_prod_type]
  exact congrArg ((-J) • ·) (sum_congr rfl fun e _ => by rw [Fintype.sum_bool, add_comm]; rfl)

def gen (m n : ℕ) (w : Arc n → ℝ) : Op m n := ∑ a, w a • hop m a

theorem gen_nn {w : Arc n → ℝ} (hw : ∀ a, 0 ≤ w a) (m : ℕ) :
    PositiveEntries (gen m n w) :=
  PositiveEntries.sum fun a _ => (hop_nn m a).smul (hw a)

theorem gen_const (m n : ℕ) (J β : ℝ) :
    gen m n (fun _ => β * J) = (-β) • H m n J := by
  rw [gen, H, smul_smul, neg_mul_neg, Finset.smul_sum]

theorem heat_eq (m n : ℕ) (J β : ℝ) :
    heat m n J β = exp (gen m n fun _ => β * J) := by rw [gen_const]; rfl

theorem hot_nn (hJ : 0 ≤ J) (hβ : 0 ≤ β) (m n : ℕ) :
    PositiveEntries ((-β) • H m n J) := by
  rw [← gen_const]
  exact gen_nn (fun _ => mul_nonneg hβ hJ) m

theorem heat_nn (hJ : 0 ≤ J) (hβ : 0 ≤ β) (m n : ℕ) :
    PositiveEntries (heat m n J β) := (hot_nn hJ hβ m n).heat

theorem Z_lower (hJ : 0 ≤ J) (hβ : 0 ≤ β) (m n : ℕ) :
    ((m : ℝ) + 2) ^ (side n ^ 2) ≤ Z m n J β := by
  have e := (hot_nn hJ hβ m n).dimension
  rw [card_state] at e
  push_cast at e
  exact e

theorem Z_pos (hJ : 0 ≤ J) (hβ : 0 ≤ β) (m n : ℕ) : 0 < Z m n J β :=
  (hot_nn hJ hβ m n).trace_exp_pos

theorem G_nonneg (hJ : 0 ≤ J) (hβ : 0 ≤ β) (m : ℕ) (x : Site n) : 0 ≤ G m J β x :=
  div_nonneg ((heat_nn hJ hβ m n).mul (pair_nn _ _ _)).trace (Z_pos hJ hβ m n).le

end QXY
