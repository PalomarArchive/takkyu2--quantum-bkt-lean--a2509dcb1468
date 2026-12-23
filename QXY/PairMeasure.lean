module

public import QXY.SignedRanges
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Positive mixed moments retain the one-sided gain in the triple coefficient. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Polar

open QXY.Mark QXY.Ray
variable {I : Type} {S T A B : Finset I} {i j k : I} {F : Mark.Field I}
variable {a b c x y z R D W : ℝ} {f g w : Finset I → ℝ}


theorem signed_hits (hy : 1 ≤ y) (hj : j ∈ S ∪ B) (hk : k ∈ S ∪ B) :
    Inspected S y 0 (coeffWt S y j * coeffWt S y k)
      (fun A => bit (j ∈ A ∪ B) * bit (k ∈ A ∪ B)) := by
  intro M u hM hu
  refine ⟨?_,(((hit_measure hy hj).mul (hit_measure hy hk)).inspected hM hu).2⟩
  let T := ({j,k} : Finset I) \ B
  have ht : T ⊆ S := by
    intro i hi
    obtain ⟨hm,hb⟩ := mem_sdiff.mp hi
    rcases mem_insert.mp hm with rfl|h
    · exact (mem_union.mp hj).resolve_right hb
    rw [mem_singleton] at h; subst i
    exact (mem_union.mp hk).resolve_right hb
  have he (A : Finset I) : bit (j ∈ A ∪ B)*bit (k ∈ A ∪ B) = bit (T ⊆ A) := by
    rw [← bit_and]
    congr 1
    apply propext
    constructor
    · rintro ⟨hj',hk'⟩ i hi
      obtain ⟨hi,hB⟩ := mem_sdiff.mp hi
      exact (mem_union.mp (insert_subset_iff.mpr ⟨hj',singleton_subset_iff.mpr hk'⟩ hi)).resolve_right hB
    intro hA
    have hh (i : I) (h : i ∈ ({j,k} : Finset I)) : i ∈ A ∪ B := by
      by_cases hc : i ∈ B
      · exact mem_union_right _ hc
      exact mem_union_left _ (hA (mem_sdiff.mpr ⟨h,hc⟩))
    exact ⟨hh j (by simp),hh k (by simp)⟩
  simp only [he,mul_zero]
  exact hM.trans (hu.2.2 T ht)

theorem weighted_pair (hy : 1 ≤ y) (hj : j ∈ S ∪ B) (hk : k ∈ S ∪ B)
    (hh : triple F i j k ≤ F.h^2) :
    Inspected S y (-3*F.h^2*(coeffWt S y j*coeffWt S y k))
      (F.h^2*(coeffWt S y j*coeffWt S y k))
      (fun A => triple F i j k * (bit (j ∈ A ∪ B) * bit (k ∈ A ∪ B))) := by
  intro M u hM hu
  obtain ⟨ha,hb⟩ := signed_hits hy hj hk hM hu
  rw [mul_zero] at ha
  simp only [mul_left_comm _ (triple _ _ _ _),← mul_sum]
  constructor
  · exact (le_of_eq (mul_left_comm ..)).trans
      ((mul_le_mul_of_nonpos_left hb (by nlinarith [sq_nonneg F.h])).trans
        (mul_le_mul_of_nonneg_right (triple_floor F i j k) ha))
  rw [mul_left_comm M]
  exact (mul_le_mul_of_nonneg_right hh ha).trans (mul_le_mul_of_nonneg_left hb (sq_nonneg _))

end QXY.Polar
