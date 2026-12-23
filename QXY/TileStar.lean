module

public import QXY.FirstSquare
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Count all oriented edge contributions once at either endpoint. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Rings

open QXY.Ray

variable {m h r n : ℕ} {x y u v : Plane} {z a b : ℝ}
variable {f g : Plane → ℝ} {L w : ℝ}

def star (m : ℕ) (x : Plane) :=
  ({(x.1+1,x.2),(x.1-1,x.2),(x.1,x.2+1),(x.1,x.2-1)} : Finset Plane).filter
    fun y => lev y ≤ m

theorem in_star : y ∈ star m x ↔ y ∈ tile m ∧ neighbor x y := by
  obtain ⟨s,t⟩ := y
  simp only [star,mem_filter,mem_insert,mem_singleton,in_tile,neighbor,stepTo,Prod.mk.injEq]
  omega

def seen (m : ℕ) : Finset Edge :=
  ((tile m) ×ˢ tile m).filter (fun e => neighbor e.1 e.2)

theorem in_seen {e : Edge} :
    e ∈ seen m ↔ e.1 ∈ tile m ∧ e.2 ∈ star m e.1 := by
  simp only [seen,mem_filter,mem_product,in_star,and_assoc]

theorem all_seen (m : ℕ) : seen m = edges m ∪ (edges m).image Prod.swap := by
  ext e
  have hu : e ∈ (edges m).image Prod.swap ↔ e.swap ∈ edges m := by
    constructor
    · rintro h
      obtain ⟨z,hz,rfl⟩ := mem_image.mp h
      exact hz
    exact fun h => mem_image.mpr ⟨_,h,rfl⟩
  rw [mem_union,hu,in_seen,in_star,in_tile,in_tile,in_edges,in_edges]
  simp only [Prod.fst_swap,Prod.snd_swap]
  constructor
  · exact fun h => (neighbor.orient h.2.2).imp (fun g => ⟨g,h.1⟩) fun g => ⟨g,h.2.1⟩
  rintro (⟨h,k⟩|⟨h,k⟩)
  · exact ⟨k,h.lower.trans k,h.1⟩
  exact ⟨h.lower.trans k,k,h.1.symm⟩

theorem swapped_disjoint (m : ℕ) : Disjoint (edges m) ((edges m).image Prod.swap) := by
  rw [disjoint_left]
  intro e he hs
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hs
  exact (in_edges.mp hz).1.opposite (in_edges.mp he).1

theorem star_sum (m : ℕ) (F : Plane → Plane → ℝ) :
    ∑ e ∈ edges m, (F e.1 e.2 + F e.2 e.1) =
      ∑ x ∈ tile m, ∑ y ∈ star m x, F x y := by
  have hd : ∑ e ∈ seen m, F e.1 e.2 = ∑ x ∈ tile m, ∑ y ∈ star m x, F x y := by
    unfold seen
    rw [sum_filter,sum_product]
    refine sum_congr rfl fun x _ => ?_
    dsimp only
    have he : star m x = (tile m).filter (fun y => neighbor x y) := by
      ext y
      simp only [in_star,mem_filter]
    rw [he,sum_filter]
  rw [← hd,all_seen,sum_union (swapped_disjoint m),sum_image (Prod.swap_injective.injOn),sum_add_distrib]
  rfl

end QXY.Rings
