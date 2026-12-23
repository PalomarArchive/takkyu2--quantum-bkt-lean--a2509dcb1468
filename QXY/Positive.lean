module

public import QXY.Model
public import Mathlib.Analysis.Matrix.Normed
import Mathlib.Tactic.Positivity

/-! Entrywise positivity, mass bounds and the full exponential series. -/

@[expose] public section
noncomputable section

open Classical Finset Matrix NormedSpace
open scoped Matrix.Norms.Operator

namespace QXY

variable {I : Type} {A B : Matrix I I ℝ} {s t : ℝ}

def PositiveEntries (A : Matrix I I ℝ) : Prop := ∀ i j, 0 ≤ A i j

theorem PositiveEntries.transpose (h : PositiveEntries A) : PositiveEntries Aᵀ :=
  fun i j => h j i

theorem PositiveEntries.smul (h : PositiveEntries A) (hs : 0 ≤ s) : PositiveEntries (s • A) :=
  fun i j => mul_nonneg hs (h i j)

theorem PositiveEntries.add (h : PositiveEntries A) (k : PositiveEntries B) :
    PositiveEntries (A + B) := fun i j => add_nonneg (h i j) (k i j)

theorem PositiveEntries.sum {α : Type} {f : α → Matrix I I ℝ} {d : Finset α}
    (h : ∀ a ∈ d, PositiveEntries (f a)) : PositiveEntries (∑ a ∈ d, f a) := by
  intro i j
  rw [Matrix.sum_apply]
  exact sum_nonneg fun a ha => h a ha i j

variable [Fintype I]

theorem PositiveEntries.mul (h : PositiveEntries A) (k : PositiveEntries B) :
    PositiveEntries (A * B) := by
  intro i j
  rw [Matrix.mul_apply]
  exact sum_nonneg fun l _ => mul_nonneg (h i l) (k l j)

theorem PositiveEntries.trace (h : PositiveEntries A) : 0 ≤ A.trace :=
  sum_nonneg fun i _ => h i i

theorem PositiveEntries.part (h : PositiveEntries A) (k : PositiveEntries B) (i j l : I) :
    A i l * B l j ≤ (A * B) i j := by
  rw [Matrix.mul_apply]
  exact single_le_sum (f := fun p => A i p * B p j)
    (fun p _ => mul_nonneg (h i p) (k p j)) (mem_univ l)

def Bound (A : Matrix I I ℝ) (s : ℝ) : Prop :=
  PositiveEntries A ∧ (∀ i, ∑ j, A i j ≤ s) ∧ (∀ i, ∑ j, A j i ≤ s)

theorem Bound.transpose (h : Bound A s) : Bound Aᵀ s :=
  ⟨h.1.transpose, h.2.2, h.2.1⟩

theorem Bound.mono (h : Bound A s) (hst : s ≤ t) : Bound A t :=
  ⟨h.1, fun i => (h.2.1 i).trans hst, fun j => (h.2.2 j).trans hst⟩

theorem Bound.rows (h : Bound A s) (k : Bound B t) (ht : 0 ≤ t) (i : I) :
    ∑ j, (A * B) i j ≤ s * t := by
  simp only [Matrix.mul_apply]
  rw [sum_comm]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (h.2.1 i) ht)
  rw [Finset.sum_mul]
  refine sum_le_sum fun j _ => ?_
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (k.2.1 j) (h.1 i j)

theorem Bound.mul (h : Bound A s) (k : Bound B t) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    Bound (A * B) (s * t) := by
  refine ⟨h.1.mul k.1, h.rows k ht, fun i => ?_⟩
  simpa only [← Matrix.transpose_mul, transpose_apply, mul_comm t s] using
    k.transpose.rows h.transpose hs i

variable [DecidableEq I]

omit [Fintype I] in
theorem positive_one : PositiveEntries (1 : Matrix I I ℝ) := by
  intro i j
  rw [Matrix.one_apply]
  split <;> simp

theorem PositiveEntries.pow (h : PositiveEntries A) (l : ℕ) : PositiveEntries (A ^ l) := by
  induction l with
  | zero => rw [pow_zero]; exact positive_one
  | succ l ih => rw [pow_succ]; exact ih.mul h

theorem exp_entry_sum (A : Matrix I I ℝ) (i j : I) :
    HasSum (fun l : ℕ => (l.factorial : ℝ)⁻¹ * (A ^ l) i j) (exp A i j) :=
  (exp_series_hasSum_exp' (𝕂 := ℝ) A).map (entryLinearMap ℝ ℝ i j)
    (continuous_id.matrix_elem i j)

theorem PositiveEntries.heat (h : PositiveEntries A) : PositiveEntries (exp A) :=
  fun i j => HasSum.nonneg (fun l => mul_nonneg (by positivity) (h.pow l i j)) (exp_entry_sum A i j)

theorem PositiveEntries.term (h : PositiveEntries A) (i j : I) (l : ℕ) :
    (l.factorial : ℝ)⁻¹ * (A ^ l) i j ≤ exp A i j := by
  have e := exp_entry_sum A i j
  exact (e.summable.le_tsum l fun p _ => mul_nonneg (by positivity) (h.pow p i j)).trans_eq e.tsum_eq

theorem PositiveEntries.diag (h : PositiveEntries A) (i : I) : 1 ≤ exp A i i := by
  simpa using h.term i i 0

theorem PositiveEntries.dimension (h : PositiveEntries A) :
    (Fintype.card I : ℝ) ≤ (exp A).trace := by
  simpa [Matrix.trace] using sum_le_sum (s := univ) fun i _ => h.diag i

theorem PositiveEntries.trace_exp_pos [Nonempty I] (h : PositiveEntries A) :
    0 < (exp A).trace :=
  lt_of_lt_of_le (Nat.cast_pos.mpr Fintype.card_pos) h.dimension

theorem trace_exp_sum (A B : Matrix I I ℝ) :
    HasSum (fun l : ℕ => (l.factorial : ℝ)⁻¹ * (A ^ l * B).trace) (exp A * B).trace := by
  have e := (exp_series_hasSum_exp' (𝕂 := ℝ) A).mul_right B
  have t := e.map (traceAddMonoidHom I ℝ) continuous_id.matrix_trace
  change HasSum (fun l : ℕ => (((l.factorial : ℝ)⁻¹ • A ^ l) * B).trace) (exp A * B).trace at t
  simpa only [Matrix.smul_mul, trace_smul, smul_eq_mul] using t

end QXY
