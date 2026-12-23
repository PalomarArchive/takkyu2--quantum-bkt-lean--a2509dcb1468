module

public import QXY.ThirdJump
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Exact linear, quadratic and higher contributions from the insertion of a clock. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Polar

open QXY.Mark QXY.Ray
variable {I : Type} {S T A B : Finset I} {i j k : I} {F : Mark.Field I}
variable {a b c x y z R D W : ℝ} {f g w : Finset I → ℝ}


def linearSum (F : Mark.Field I) (A : Finset I) := ∑ j ∈ A, swing F j A

theorem log_decomposition (F : Mark.Field I) (A : Finset I) :
    F.logValue A = A.card*logAmp F.c - riseRate F.c*linearSum F A -
      curvature F.c/2*quad F A - third F A := by
  rw [Mark.Field.logValue,linearSum,quad,third,← nsmul_eq_mul,← sum_const,mul_sum,mul_sum,
    ← sum_sub_distrib,← sum_sub_distrib,← sum_sub_distrib]
  exact sum_congr rfl fun j _ => by rw [higher,show F.atHop j A=F.c+swing F j A from rfl]; ring

theorem delta_poly (F : Mark.Field I) (hi : i ∉ A) :
    deltaOn F.logValue i A =
      logAmp F.c - riseRate F.c * deltaOn (linearSum F) i A -
      curvature F.c/2 * deltaOn (quad F) i A - deltaOn (third F) i A := by
  simp only [deltaOn,log_decomposition,card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one]
  ring

theorem scatter_bound (hy : 1 ≤ y) (hd : Disjoint S B) (hi : i ∉ S ∪ B)
    (h : (S.card*y+B.card+1:ℝ)*F.h ≤ R) :
    Expense S y (fun A => deltaOn (linearSum F) i (A ∪ B)) (2*R) := by
  have hh : (S.card*y+B.card:ℝ)*F.h ≤ R := by linarith [F.nn]
  have hv := expense_sum (S∪B) _ _ (fun j hj => (hit_measure hy hj).mul
    ((constant S y (F.a j i)).up (by linarith) (F.abs j i)))
  rw [← sum_mul,hits_total hd] at hv
  refine (((swing_expense hy hd F i hh).add hv).up (by linarith) (by linarith)).congr ?_
  intro A ha
  have hk := union_subset_union ha (Subset.refl B)
  change _ = deltaOn (fun U => ∑ j ∈ U, swing F j U) i (A ∪ B)
  rw [jump_scatter F (mt (@hk i) hi),sum_restrict hk]

end QXY.Polar
