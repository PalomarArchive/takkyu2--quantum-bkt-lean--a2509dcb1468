module

public import QXY.Reindexed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Transfer pins from a new family to the children and show the clearance of all actual probes. -/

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

def coverPins (s : Site n → Site n) (X : Finset (Label n)) (r : ℕ) (f : Sheet) :=
  (∀ x ∈ X.toLeft, Pin f (s x) r) ∧ pins X.toRight (2*r) f

def holdBack (d r : ℕ) (s : Site n → Site n) (A B : Finset (Site n)) (f : Sheet) :=
  (∀ x ∈ A, ¬TestSite d A B x → Pin f (s x) r) ∧ pins B (2*r) f

variable {f : Sheet}

theorem coverPins.atNode {X : Finset (Label n)} (hf : coverPins id X R f)
    (hi : i ∈ X) : Pin f (origin i) (radiusOf R i) := by
  rcases i with x|x
  · exact hf.1 x (mem_toLeft.mpr hi)
  exact hf.2 x (mem_toRight.mpr hi)

theorem cover_atomic (hb : Bounds d k r b R) (hs : Shift k s)
    (hf : Usable n f) (hx : coverPins id (renew d k A B F) R f) (hy : y ∈ held d A B F) :
    Pin f (s y) (oldRadius d r b A B y) := by
  have hi : leader d A B y ∈ nodes d A B F := mem_union_left _ (mem_image_of_mem _ hy)
  have ht := hx.atNode (mem_image_of_mem (port d k A B F) hi)
  exact ht.covers hf.rise ((port_fit k hi).child hb hs _ hy rfl)

theorem cover_big (hb : Bounds d k r b R)
    (hf : Usable n f) (hx : coverPins id (renew d k A B F) R f) : pins B (2*r) f := by
  intro y hy
  have hi : Sum.inr y ∈ nodes d A B F := big_node.mpr hy
  have ht := hx.atNode (mem_image_of_mem (port d k A B F) hi)
  exact ht.covers hf.rise ((port_fit k hi).big hb _ rfl)

theorem test_iff : x ∈ trials d A B ↔ TestSite d A B x := by
  simp [trials]

theorem TestSite.original (hx : TestSite d A B x) : x ∈ A := (mem_filter.mp hx.1).1

theorem TestSite.other (hx : TestSite d A B x) (hs : Shift k s)
    (hy : y ∈ A) (hne : x ≠ y) : d < dist (s x) (s y)+k :=
  (solo_far hx.1 hy hne).trans_le (hs.space _ _)

theorem TestSite.large (hx : TestSite d A B x) (hs : Shift k s)
    (hy : y ∈ B) : d < dist (s x) y+k := by
  have := hx.2 _ hy
  have := dist_tri x (s x) y
  have he := hs.single x
  rw [dist_symm] at he
  omega

theorem test_inj (hs : Shift k s) (hd : k ≤ d) : Set.InjOn s (trials d A B) := by
  intro x hx y hy he
  by_contra hn
  have hu := (test_iff.mp hx).other hs (test_iff.mp hy).original hn
  rw [he,Ray.dist_self] at hu
  omega

theorem test_apart (hs : Shift k s) (hd : k+m ≤ d) :
    Apart m ((trials d A B).image s) := by
  intro x hx y hy he
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hx
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hy
  have := (test_iff.mp hv).other hs (test_iff.mp hu).original
    (fun h => he (congrArg s h))
  omega

theorem back_admits (hs : Shift k s) (hd : k+h+2*r ≤ d+1)
    (hx : TestSite d A B x) (hf : Probe (s x) r h f) : Admits (holdBack d r s A B) f := by
  have hv (y) (hy : y ∈ A) (ht : ¬TestSite d A B y) : Admits (fun g => Pin g (s y) r) f :=
    hf.satisfies (by have := hx.other hs hy (by rintro rfl; contradiction); omega)
  have hu (y) (hy : y ∈ B) : Admits (fun g => Pin g y (2*r)) f :=
    hf.satisfies (by have := hx.large hs hy; omega)
  exact ⟨⟨fun _ hy ht => (hv _ hy ht).1,fun _ hy => (hu _ hy).1⟩,
    fun g hg _ => ⟨fun _ hy ht => (hv _ hy ht).2 g (hg.1 _ hy ht) _,
      fun _ hy => (hu _ hy).2 g (hg.2 _ hy) _⟩⟩

end QXY.Cluster
