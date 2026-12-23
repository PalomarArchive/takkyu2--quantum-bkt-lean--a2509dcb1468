module

public import QXY.Sparse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! From survival of a shift to the probability of a nonzero winding, with arbitrary source terms. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Ray

variable {n : ℕ}

theorem completion_range (k j : ℕ) (B : Finset (Site n)) :
    0 ≤ completion n k j B ∧ completion n k j B ≤ 1 := by
  induction k generalizing j B with
  | zero => rw [completion]; split <;> norm_num
  | succ k ih =>
    rw [completion]
    exact ⟨(nextMask j B).nonneg fun X => (ih (j+1) X).1,
      ((nextMask j B).mono (g := fun _ => 1) fun X => (ih (j+1) X).2).trans_eq
        ((nextMask j B).const 1)⟩

theorem success_le (k : ℕ) (B : Finset (Site n)) : success k B ≤ 1 :=
  ((roll (univ : Finset (Site n)).toList).mono (f := fun F => completion n k 0 (B ∪ F))
    (g := fun _ => 1) fun F => (completion_range k 0 (B ∪ F)).2).trans_eq (Mean.const _ _)

theorem success_nn (k : ℕ) (B : Finset (Site n)) : 0 ≤ success k B :=
  (roll _).nonneg (fun F => (completion_range k 0 (B ∪ F)).1)

theorem count_total {E : Type} {w a : E → ℝ} (hw : ∀ x, 0 < w x)
    (ha : Density w a) (W : E → ℝ) :
    count w W a 0 + score w W a ≤ massOf w a := by
  let s := fun z => (slice_density ha W z).total.hasSum
  refine hasSum_le (fun x => ?_) ((s 0).add ((s 1).add (s (-1)))) ha.total.hasSum
  simp only [slice]
  have := mul_nonneg (hw x).le (ha.nn x)
  split_ifs <;> linarith

theorem survive {k : ℕ} {M : Medium n} {a : Stream n → ℝ} {B : Finset (Site n)}
    (hh : huge n k) (ha : Density M.w a) (hb : Boundary B a) :
    success k B * massOf M.w a ≤ 2 * (massOf M.w a - count M.w M.W a 0) := by
  have hs := release_score hh ha hb
  have ht := count_total M.pos ha M.W
  have h₁ := score_nn M.pos ha M.W
  have h₂ := mul_le_of_le_one_left (show 0 ≤ massOf M.w a - count M.w M.W a 0 by linarith)
    (success_le k B)
  linarith

theorem winding_event {k : ℕ} {M : Medium n} {a : Stream n → ℝ} {B : Finset (Site n)}
    (hh : huge n k) (ha : Density M.w a) (hb : Boundary B a) :
    success k B * massOf M.w a ≤
      2 * ∑' x, M.w x * a x * bit (M.W x ≠ 0) := by
  refine (survive hh ha hb).trans_eq (congrArg (fun z : ℝ => 2*z) ?_)
  rw [count,massOf,massOf,← ha.total.tsum_sub (slice_density ha M.W 0).total]
  exact tsum_congr fun x => by by_cases h : M.W x = 0 <;> simp [h,slice,bit]

end QXY.Ray
