module

public import QXY.PerimeterWalk
public import QXY.InwardEdges
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Bound the radial boundary data by the tangential energy. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Rings

open QXY.Ray

variable {m h r n : ℕ} {x y u v : Plane} {z a b : ℝ}

variable [NeZero m] {f : Plane → ℝ}

theorem rim_sum (f : Plane → ℝ) :
    series (rim m) f = ∑ i : Wheel m, (f (point (i+1))-f (point i))^2 := by
  symm
  refine sum_bij (fun i _ => (point i,point (i+1))) ?_ ?_ ?_ ?_
  · intro i _
    rw [in_rim]
    exact ⟨point_along i,point_lev i,point_lev (i+1)⟩
  · intro i _ j _ he
    exact point_inj (congrArg Prod.fst he)
  · intro e he
    obtain ⟨ht,hx,hy⟩ := in_rim.mp he
    obtain ⟨j,hj⟩ := point_onto hx
    refine ⟨j,mem_univ _,Prod.ext hj ?_⟩
    rw [← hj] at ht
    exact along_unique (point_along j) ht
      ((point_lev (j+1)).trans (point_lev j).symm) (hy.trans (point_lev j).symm)
  intro i _
  exact sub_sq_comm (f (point (i+1))) (f (point i))

def circuit (m : ℕ) (f : Plane → ℝ) (i : Wheel m) := f (point i)

def variance (m : ℕ) (f : Plane → ℝ) (c : ℝ) :=
  ∑ e ∈ radial m, (f e.1-c)^2

theorem variance_le (f : Plane → ℝ) (a : ℝ) :
    variance m f a ≤ ∑ i : Wheel m, (circuit m f i-a)^2 := by
  have he : (radial m).image Prod.fst ⊆ univ.image (point (m:=m)) := by
    rintro _ h
    obtain ⟨e,he,rfl⟩ := mem_image.mp h
    obtain ⟨i,hi⟩ := point_onto (in_radial.mp he).2.1
    exact mem_image.mpr ⟨i,mem_univ _,hi⟩
  have h := sum_le_sum_of_subset_of_nonneg (f:=fun x => (f x-a)^2) he
    (fun _ _ _ => sq_nonneg _)
  rw [sum_image radial_inj,sum_image point_inj.injOn] at h
  exact h

theorem perimeter_cost (hm : 2 ≤ m) (f : Plane → ℝ) :
    pitch m ^ 2 * variance m f (mean (circuit m f)) ≤ series (rim m) f := by
  rw [rim_sum]
  have h := centered_gap (N:=8*m) (by omega) (circuit m f)
  rw [Nat.cast_mul,Nat.cast_ofNat] at h
  exact (mul_le_mul_of_nonneg_left (variance_le f _) (sq_nonneg _)).trans h

end QXY.Rings
