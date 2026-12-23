module

public import QXY.TripleOrder
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Polarization of the sum over all midpoints after inserting one extra clock. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Polar

open QXY.Mark QXY.Ray
variable {I : Type} {S T A B : Finset I} {i j k : I} {F : Mark.Field I}
variable {a b c x y z R D W : ℝ} {f g w : Finset I → ℝ}


def swing (F : Mark.Field I) (i : I) (A : Finset I) := ∑ j ∈ A, F.a i j

theorem swing_step (F : Mark.Field I) (i : I) (hi : i ∉ A) (j : I) :
    swing F j (insert i A) = swing F j A + F.a j i := by simp [swing,hi,add_comm]

def quad (F : Mark.Field I) (A : Finset I) := ∑ j ∈ A, (swing F j A)^2

def pairs (F : Mark.Field I) (i : I) (A : Finset I) :=
  ∑ j ∈ A, ∑ k ∈ A, triple F i j k

theorem pair_formula (F : Mark.Field I) (i : I) (A : Finset I) :
    pairs F i A = (swing F i A)^2 + 2 * ∑ j ∈ A, F.a j i * swing F j A := by
  unfold pairs triple swing
  simp only [sum_add_distrib,← mul_sum]
  rw [sum_comm (f := fun j k => F.a k i * F.a k j)]
  simp only [← mul_sum,← sum_mul]
  ring

theorem quad_step (F : Mark.Field I) (hi : i ∉ A) :
    deltaOn (quad F) i A = pairs F i A + ∑ j ∈ A, F.a j i ^ 2 := by
  rw [deltaOn,quad,quad,sum_insert hi,swing_step _ _ hi,F.zero,add_zero,pair_formula,
    add_sub_assoc,← sum_sub_distrib,add_assoc,mul_sum,← sum_add_distrib]
  congr 1
  exact sum_congr rfl fun j _ => by rw [swing_step _ _ hi]; ring

theorem jump_scatter (F : Mark.Field I) (hi : i ∉ A) :
    deltaOn (fun B => ∑ j ∈ B, swing F j B) i A =
      swing F i A + ∑ j ∈ A, F.a j i := by
  simp only [deltaOn,sum_insert hi,swing_step _ _ hi,F.zero,add_zero,sum_add_distrib]
  ring

theorem triple_floor (F : Mark.Field I) (i j k : I) : -3*F.h^2 ≤ triple F i j k := by
  have h (u v w : I) : -(F.h^2) ≤ F.a u v * F.a u w := by
    apply (abs_le.mp _).1
    rw [abs_mul,sq]
    exact mul_le_mul (F.abs _ _) (F.abs _ _) (abs_nonneg _) F.nn
  unfold triple
  linarith [h i j k,h j i k,h k i j]

end QXY.Polar
