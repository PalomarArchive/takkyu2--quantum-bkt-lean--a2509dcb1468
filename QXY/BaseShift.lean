module

public import QXY.FieldCharge
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Varying one event with an additional set of fixed clocks. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Mark

open QXY.Ray

variable {I : Type} {S : Finset I} {a b y M : ℝ} {h f g : Finset I → ℝ}

variable {T B : Finset I} {u v z l r : ℝ} {i j : I}

namespace Field

variable (F : Field I) {R : ℝ}

def logValue (A : Finset I) := ∑ j ∈ A, logAmp (F.atHop j A)

theorem atHop_shift (hd : Disjoint S B) (i : I) :
    F.atHop i (S ∪ B) = F.atHop i S + ∑ j ∈ B, F.a i j := by
  rw [atHop,atHop,sum_union hd,add_assoc]

theorem shift_bound (B : Finset I) (i : I) : |∑ j ∈ B, F.a i j| ≤ B.card*F.h :=
  (abs_sum_le_sum_abs ..).trans ((sum_le_sum (fun j _ => F.abs i j)).trans_eq (by simp))

theorem shifted_cost (hy : 1 ≤ y) (hd : Disjoint S B)
    (h : |F.c|+(S.card*y+B.card:ℝ)*F.h ≤ R) (i : I) :
    Expense S y (fun A => F.atHop i (A ∪ B)) R := by
  have he := (F.eval_cost hy i S).add (constant S y (∑ j ∈ B, F.a i j))
  refine (he.up (by linarith) (by linarith [F.shift_bound B i])).congr ?_
  exact fun A hA => (F.atHop_shift (hd.mono_left hA) i).symm

theorem shifted_jump (hy : 1 ≤ y) (hr : R < 1) (hd : Disjoint S B)
    (h : |F.c|+(S.card*y+B.card+1:ℝ)*F.h ≤ R) (hi : i ∉ S) (hb : i ∉ B) (j : I) :
    Expense S y (fun A => logAmp (F.atHop j (insert i (A ∪ B)))-logAmp (F.atHop j (A ∪ B)))
      (R*F.h*(1-R^2)⁻¹) := by
  let g := fun A => F.atHop j (A ∪ B)
  let k := fun A => F.atHop j (insert i (A ∪ B))
  have hk : Expense S y k R := by
    have hv := F.shifted_cost hy (disjoint_insert_right.mpr ⟨hi,hd⟩) (R := R) ?_ j
    · simpa only [k,union_insert] using hv
    rw [card_insert_of_notMem hb,Nat.cast_add,Nat.cast_one,← add_assoc]; exact h
  have hg : Expense S y g R := F.shifted_cost hy hd (by linarith [F.nn]) j
  refine expense_log_diff hy hr hk hg ?_
  refine ((constant S y (F.a j i)).up (by linarith) (F.abs j i)).congr fun A ha => ?_
  change F.a j i = k A - g A
  rw [show k A = g A + F.a j i from F.atHop_insert _ (fun h =>
    (mem_union.mp h).elim (mt (@ha i) hi) hb),add_sub_cancel_left]

end Field

end QXY.Mark
