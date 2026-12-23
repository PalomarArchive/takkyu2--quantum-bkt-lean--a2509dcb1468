module

public import QXY.CubicCost
public import QXY.SignedRanges
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Total remainder at a site, with one extra clock and an arbitrary set of old clocks. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Polar

open QXY.Mark QXY.Ray
variable {I : Type} {S T A B : Finset I} {i j k : I} {F : Mark.Field I}
variable {a b c x y z R D W : ℝ} {f g w : Finset I → ℝ}


def third (F : Mark.Field I) (A : Finset I) := ∑ j ∈ A, higher F.c (swing F j A)

theorem third_step (F : Mark.Field I) (hi : i ∉ A) :
    deltaOn (third F) i A = higher F.c (swing F i A) +
      ∑ j ∈ A, (higher F.c (swing F j (insert i A))-higher F.c (swing F j A)) := by
  rw [deltaOn,third,third,sum_insert hi,swing_step _ i hi,F.zero,add_zero,
    sum_sub_distrib,add_sub_assoc]

theorem sum_restrict {U V : Finset I} (h : U ⊆ V) (g : I → ℝ) :
    (∑ j ∈ U, g j) = ∑ j ∈ V, bit (j ∈ U)*g j := by
  rw [← sum_subset h (f:=fun j => bit (j ∈ U)*g j) (fun j _ hj => by rw [bit_false hj,zero_mul])]
  exact sum_congr rfl fun j hj => by rw [bit_true hj,one_mul]

theorem swing_expense (hy : 1 ≤ y) (hd : Disjoint S B) (F : Mark.Field I) (i : I)
    (h : (S.card*y+B.card:ℝ)*F.h ≤ R) :
    Expense S y (fun A => swing F i (A ∪ B)) R := by
  have hv := expense_sum (S∪B) _ _ (fun j hj => (hit_measure hy hj).mul
    ((constant S y (F.a i j)).up (by linarith) (F.abs i j)))
  rw [← sum_mul,hits_total hd] at hv
  exact (hv.up (by linarith) h).congr fun A ha => (sum_restrict
    (union_subset_union ha (Subset.refl _)) (F.a i)).symm

theorem third_expense (hy : 1 ≤ y) (hd : Disjoint S B) (hi : i ∉ S ∪ B)
    (hr : |F.c|+R < 1) (h : (S.card*y+B.card+1:ℝ)*F.h ≤ R) :
    Expense S y (fun A => deltaOn (third F) i (A ∪ B)) (excessSlope |F.c| R * (4/3*R)) := by
  have hy' : 0 ≤ y := by linarith
  have hR : 0 ≤ R :=
    (mul_nonneg (by positivity) F.nn).trans h
  have hh : (S.card*y+B.card:ℝ)*F.h ≤ R := by linarith [F.nn]
  have ht := excess_nn hR hr
  have hp (j : I) : Expense S y (fun A => higher F.c (swing F j (insert i (A ∪ B))) -
      higher F.c (swing F j (A ∪ B))) (excessSlope |F.c| R * F.h) := by
    refine expense_increment hy hr ?_ (swing_expense hy hd F j hh) ?_
    · refine (((swing_expense hy hd F j le_rfl).add (constant S y (F.a j i))).up
        (by linarith) (b:=R) (by linarith [F.abs j i])).congr ?_
      exact fun A ha => (swing_step F i (fun h' => hi (union_subset_union ha (Subset.refl B) h')) j).symm
    refine ((constant S y (F.a j i)).up (by linarith) (F.abs j i)).congr fun A ha => ?_
    rw [swing_step F i (fun h' => hi (union_subset_union ha (Subset.refl B) h')),add_sub_cancel_left]
  have hg := expense_sum (S∪B) _ _ fun j hj => (hit_measure hy hj).mul (hp j)
  rw [← sum_mul,hits_total hd] at hg
  have hv := expense_higher hy hr (swing_expense hy hd F i hh)
  refine ((hv.add hg).up (by linarith) ?_).congr ?_
  · linarith only [mul_le_mul_of_nonneg_left hh ht]
  intro A ha
  have hk := union_subset_union ha (Subset.refl B)
  rw [third_step F (mt (@hk i) hi),sum_restrict hk]

end QXY.Polar
