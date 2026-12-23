module

public import QXY.KeepSets
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! On each branch, change only the successful probes. All previous obligations on the other blocks remain valid. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Cluster

open QXY.Ray QXY.Rough

open QXY.Rings

variable {n d r k h D m : ℕ} {x y z : Site n} {A B F : Finset (Site n)}
variable {u v : Plane} {s : Site n → Site n}
variable {R b : ℕ} {i j : Label n}
variable {M : Ground n} {U V : Device} {E K : ℝ} {t : Chance} {P : Finset (Site n) → ℝ}
variable {G : Rules}

structure Timing (d k h r b D R : ℕ) : Prop extends Bounds d k r b R where
  margin : k+2*h ≤ d
  width : k+h+2*r ≤ d+1
  stop : k+h+b ≤ d+1
  slow : h+D ≤ b+1
  size : r ≤ b
  live : 0 < D

def freed (d : ℕ) (s : Site n → Site n) (A B F : Finset (Site n)) :=
  (trials d A B \ F).image s

variable {f : Sheet}

theorem clear_test (ht : Timing d k h r b D R) (hs : Shift k s) (hy : y ∈ A)
    (he : ¬TestSite d A B y ∨ y ∈ F) :
    ∀ v ∈ freed d s A B F, h+b ≤ dist (s y) v := by
  intro v hv
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
  obtain ⟨hx,hf⟩ := mem_sdiff.mp hx
  have hx := test_iff.mp hx
  have hn : x ≠ y := by rintro rfl; exact hf (he.resolve_left (not_not.mpr hx))
  have := hx.other hs hy hn
  rw [dist_symm]
  have := ht.stop
  omega

theorem clear_large (ht : Timing d k h r b D R) (hs : Shift k s) (hy : y ∈ B) :
    ∀ v ∈ freed d s A B F, h+2*r ≤ dist y v := by
  intro v hv
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
  have := (test_iff.mp (mem_sdiff.mp hx).1).large hs hy
  rw [dist_symm]
  have := ht.width
  omega

theorem store_checks (ht : Timing d k h r b D R) (hs : Shift k s)
    (hv : Adjust (freed d s A B F) r h V) (hf : Usable n f)
    (hg : coverPins id (renew d k A B F) R f) :
    Buffered (holdBack d r s A B) ((trials d A B).image s)
      (selected (trials d A B) s F) [] r b (V f) := by
  have hm (x) (hx : TestSite d A B x) (hy : x ∈ F) : Pin (V f) (s x) b := by
    have he : x ∈ held d A B F := mem_filter.mpr ⟨hx.original,.inr hy⟩
    have h := cover_atomic ht.toBounds hs hf hg he
    rw [oldRadius,ite_eq_left hx] at h
    exact hv.keepPin hf h (clear_test ht hs hx.original (.inr hy))
  refine ⟨⟨?_,?_⟩,?_,by simp,?_⟩
  · intro x hx hh
    have he : x ∈ held d A B F := mem_filter.mpr ⟨hx,.inl hh⟩
    have h := cover_atomic ht.toBounds hs hf hg he
    rw [oldRadius,ite_eq_right hh] at h
    refine hv.keepPin hf h fun v hv => le_trans ?_ (clear_test ht hs hx (.inl hh) _ hv)
    have := ht.size; omega
  · exact fun _ hy => hv.keepPin hf (cover_big ht.toBounds hf hg _ hy) (clear_large ht hs hy)
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    by_cases hh : x ∈ F
    · exact ((hm x (test_iff.mp hx) hh).shrink ht.size).1
    exact hv.level hf _ (mem_image_of_mem _ (mem_sdiff.mpr ⟨hx,hh⟩))
  intro y _ hy
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
  exact hm x (test_iff.mp (mem_inter.mp hx).2) (mem_inter.mp hx).1

theorem region_weaken (s : Site n → Site n) (X : Finset (Label n)) (d r : ℕ)
    (hg : Region (holdBack d r s X.toLeft X.toRight)
      ((trials d X.toLeft X.toRight).image s) r f) : coverPins s X r f := by
  refine ⟨?_,hg.1.2⟩
  intro x hx
  by_cases ht : TestSite d X.toLeft X.toRight x
  · exact hg.2 _ (mem_image_of_mem _ (test_iff.mpr ht))
  exact hg.1.1 _ hx ht

end QXY.Cluster
