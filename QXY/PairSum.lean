module

public import QXY.PairMeasure
public import QXY.ThirdJump
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Ordered triples summed against arbitrary positive Boolean monomial moments. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Polar

open QXY.Mark QXY.Ray
variable {I : Type} {S T A B : Finset I} {i j k : I} {F : Mark.Field I}
variable {a b c x y z R D W : ℝ} {f g w : Finset I → ℝ}


theorem total_pair (hy : 1 ≤ y) (hd : Disjoint S B)
    (ho : Ordered F (insert i (S ∪ B))) :
    Inspected S y (-3*((S.card*y+B.card)*F.h)^2) (((S.card*y+B.card)*F.h)^2)
      (fun A => pairs F i (A ∪ B)) := by
  have he (j) (hj : j ∈ S ∪ B) (k) (hk : k ∈ S ∪ B) : triple F i j k ≤ F.h^2 :=
    ho _ (mem_insert_self ..) _ (mem_insert_of_mem hj) _ (mem_insert_of_mem hk)
  have ht := inspected_sum (U:=S∪B) fun j hj => inspected_sum (U:=S∪B) fun k hk =>
    weighted_pair hy hj hk (he j hj k hk)
  simp only [← mul_sum,← sum_mul,hits_total hd] at ht
  refine (ht.relax (by exact le_of_eq (by ring)) (by exact le_of_eq (by ring))).congr ?_
  intro A ha
  have h := union_subset_union ha (Subset.refl B)
  rw [pairs,sum_restrict h]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_restrict h,mul_sum]
  exact sum_congr rfl fun k _ => by ring

theorem one_jump {w' : I → ℝ} (hy : 1 ≤ y) (hd : Disjoint S B) (h : ∀ j ∈ S ∪ B, |w' j| ≤ R) :
    Expense S y (fun A => ∑ j ∈ A ∪ B, w' j) ((S.card*y+B.card)*R) := by
  have hv := expense_sum (S ∪ B) _ _ (fun j hj => (hit_measure hy hj).mul
    ((constant S y (w' j)).up (by linarith) (h j hj)))
  rw [← sum_mul,hits_total hd] at hv
  exact hv.congr fun A ha => (sum_restrict (union_subset_union ha (Subset.refl B)) w').symm

theorem quad_range (hy : 1 ≤ y) (hd : Disjoint S B) (hi : i ∉ S ∪ B)
    (ho : Ordered F (insert i (S ∪ B))) (h : (S.card*y+B.card+1:ℝ)*F.h ≤ R) :
    Inspected S y (-3*R^2) (R^2) (fun A => deltaOn (quad F) i (A ∪ B)) := by
  have hx (j : I) (_ : j ∈ S ∪ B) : |F.a j i ^ 2| ≤ F.h^2 := by
    rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (F.abs j i) _
  have hr := (one_jump hy hd hx).inspected
  have h' := mul_nonneg (show 0 ≤ (S.card*y+B.card:ℝ) by
    have : 0 ≤ y := by linarith
    positivity) F.nn
  have ht := pow_le_pow_left₀ (show 0 ≤ (S.card*y+B.card+1:ℝ)*F.h by linarith [F.nn]) h 2
  refine ((inspected_add (total_pair hy hd ho) hr).relax ?_ ?_).congr ?_
  · nlinarith only [ht,mul_nonneg h' F.nn,sq_nonneg F.h]
  · nlinarith only [ht,mul_nonneg h' F.nn,sq_nonneg F.h]
  intro A ha
  exact (quad_step F (fun h' => hi (union_subset_union ha (Subset.refl B) h'))).symm

end QXY.Polar
