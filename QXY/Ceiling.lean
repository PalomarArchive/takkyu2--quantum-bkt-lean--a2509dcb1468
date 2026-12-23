module

public import QXY.Alphabet
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Increasing a local ceiling preserves every old word and allows more intermediate states. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Bose

open Matrix NormedSpace

variable {m k n ν : ℕ} {s : ℝ} {u : Site n → ℝ}

def extend (h : m ≤ k) (σ : State m n) : State k n :=
  fun x => Fin.castLE (by omega) (σ x)

theorem extend_inj (h : m ≤ k) : Function.Injective (extend (n:=n) h) := by
  intro σ τ he
  funext x
  exact Fin.ext (congrArg (fun ρ : State k n => (ρ x).val) he)

@[simp] theorem extend_eq (h : m ≤ k) (σ τ : State m n) (x : Site n) :
    extend h σ x = extend h τ x ↔ σ x = τ x := by
  simp [extend]

def Below (h : m ≤ k) (A : Op m n) (B : Op k n) :=
  ∀ σ τ, A σ τ ≤ B (extend h σ) (extend h τ)

variable {h : m ≤ k} {A C : Op m n} {B D : Op k n}

theorem Below.mul (ha : Below h A B) (hc : Below h C D)
    (hb : PositiveEntries B) (hf : PositiveEntries C) (hd : PositiveEntries D) :
    Below h (A*C) (B*D) := by
  intro σ τ
  rw [Matrix.mul_apply,Matrix.mul_apply]
  let f (ρ : State k n) := B (extend h σ) ρ * D ρ (extend h τ)
  refine le_trans (b := ∑ ρ : State m n, f (extend h ρ)) (sum_le_sum fun ρ _ =>
    mul_le_mul (ha σ ρ) (hc ρ τ) (hf ρ τ) (hb _ _)) ?_
  rw [← sum_image (extend_inj h).injOn]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => mul_nonneg (hb _ _) (hd _ _)

theorem Below.trace (ha : Below h A B) (hb : PositiveEntries B) : A.trace ≤ B.trace := by
  refine le_trans (b := ∑ σ : State m n, B.diag (extend h σ))
    (sum_le_sum fun σ _ => ha σ σ) ?_
  rw [← sum_image (extend_inj h).injOn]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => hb _ _

theorem below_one (h : m ≤ k) (n : ℕ) : Below h (1 : Op m n) 1 := by
  intro σ τ
  simp only [Matrix.one_apply,(extend_inj h).eq_iff,le_refl]

theorem below_create (h : m ≤ k) (x : Site n) : Below h (create m x) (create k x) := by
  intro σ τ
  simp only [create,Matrix.of_apply,extend_eq]
  exact le_rfl

theorem below_move (h : m ≤ k) (x y : Site n) : Below h (move m x y) (move k x y) :=
  (below_create h x).mul (fun σ τ => below_create h y τ σ) (create_nn k x)
    (create_nn m y).transpose (create_nn k y).transpose

theorem below_letter (h : m ≤ k) (ν : ℕ) (s : ℝ) (u : Site n → ℝ) (a : Glyph n) :
    Below h (letter m ν s u a) (letter k ν s u a) := by
  rcases a with e|x
  · exact below_move h _ _
  intro σ τ
  simp only [stay_eq,diagonal_apply,(extend_inj h).eq_iff]
  exact le_rfl

theorem below_run (h : m ≤ k) (hs : Height k ν s) (hu : Slots u) (v : List (Glyph n)) :
    Below h (run m ν s u v) (run k ν s u v) := by
  induction v with
  | nil => exact below_one h n
  | cons a v ih =>
    exact (below_letter h ν s u a).mul ih (letter_nn hs hu a)
      (run_nn (hs.drop h) hu v) (run_nn hs hu v)

end QXY.Bose
