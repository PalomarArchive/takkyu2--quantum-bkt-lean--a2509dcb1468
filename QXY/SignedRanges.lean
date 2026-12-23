module

public import QXY.JumpSquares
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! One-sided estimates propagate through sums, even for signed interpolation weights. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Polar

open QXY.Mark QXY.Ray
variable {I : Type} {S T A B : Finset I} {i j k : I} {F : Mark.Field I}
variable {a b c x y z R D W : ℝ} {f g w : Finset I → ℝ}


theorem inspected_add {l r s t : ℝ} (h : Inspected S y l r f) (h' : Inspected S y s t g) :
    Inspected S y (l+s) (r+t) (fun A => f A+g A) := by
  intro M u hM hu
  simp only [mul_add,sum_add_distrib]
  exact ⟨add_le_add (h hM hu).1 (h' hM hu).1,add_le_add (h hM hu).2 (h' hM hu).2⟩

theorem inspected_sum {J : Type} {U : Finset J} {l r : J → ℝ} {f : J → Finset I → ℝ}
    (h : ∀ j ∈ U, Inspected S y (l j) (r j) (f j)) :
    Inspected S y (∑ j ∈ U, l j) (∑ j ∈ U, r j) (fun A => ∑ j ∈ U, f j A) := by
  intro M u hM hu
  simp only [mul_sum]
  rw [sum_comm (s:=S.powerset)]
  exact ⟨sum_le_sum fun j hj => (h j hj hM hu).1,sum_le_sum fun j hj => (h j hj hM hu).2⟩

theorem inspected_scale {l r : ℝ} (h : Inspected S y l r f) (ha : 0 ≤ a) :
    Inspected S y (a*l) (a*r) (fun A => a*f A) := by
  intro M u hM hu
  simp only [mul_left_comm _ a,← mul_sum]
  exact ⟨mul_le_mul_of_nonneg_left (h hM hu).1 ha,mul_le_mul_of_nonneg_left (h hM hu).2 ha⟩

theorem inspected_sub {l r s t : ℝ} (h : Inspected S y l r f) (h' : Inspected S y s t g) :
    Inspected S y (l-t) (r-s) (fun A => f A-g A) := by
  intro M u hM hu
  simp only [mul_sub,sum_sub_distrib]
  exact ⟨sub_le_sub (h hM hu).1 (h' hM hu).2,sub_le_sub (h hM hu).2 (h' hM hu).1⟩

theorem inspected_const (S : Finset I) (y c : ℝ) :
    Inspected S y c c (fun _ => c) := by
  intro M u _ hu
  have he : (∑ A ∈ S.powerset, u A) = M := by
    simpa only [Mark.mass,bit_true (empty_subset _),mul_one] using hu.1
  rw [← sum_mul,he]
  exact ⟨le_rfl,le_rfl⟩

def coeffWt (S : Finset I) (y : ℝ) (j : I) := if j ∈ S then y else 1

theorem hit_measure (hy : 1 ≤ y) (hj : j ∈ S ∪ B) :
    Expense S y (fun A => bit (j ∈ A ∪ B)) (coeffWt S y j) := by
  by_cases h : j ∈ B
  · rw [show (fun (A : Finset I) => bit (j ∈ A ∪ B)) = fun _ => 1 from
      funext fun A => bit_true (mem_union_right A h)]
    refine (constant S y 1).up (by linarith) ?_
    unfold coeffWt; split <;> simp [hy]
  rw [coeffWt,ite_eq_left ((mem_union.mp hj).resolve_right h)]
  exact (coordinate S hy j).congr fun A _ => by simp [h]

theorem hits_total (hd : Disjoint S B) (y : ℝ) :
    ∑ j ∈ S ∪ B, coeffWt S y j = S.card*y+B.card := by
  rw [sum_union hd]
  have h : ∀ j ∈ B, j ∉ S := fun _ hj => disjoint_left.mp hd.symm hj
  rw [sum_congr rfl (fun j hj => show coeffWt S y j = y from ite_eq_left hj),
    sum_congr rfl (fun j hj => show coeffWt S y j = 1 from ite_eq_right (h j hj))]
  simp

end QXY.Polar
