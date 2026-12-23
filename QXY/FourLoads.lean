module

public import QXY.StarQuota
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Count each incident event on its unique outgoing representative. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Weave

open QXY.Ray QXY.Rough QXY.Mark QXY.Polar QXY.Cascade QXY.Mosaic

variable {m n d : ℕ} {σ τ : State m n} {x : Site n} {a : Arc n} {b : Bool}
variable {s t : Frame n d} {u : Event (TypeArc n)} {E A : Finset (Moment n)} {j k l : ℕ}

theorem near_both (x : Site n) : near x = half x true ∪ half x false := by
  ext a
  simp [mem_near,half,hit]

theorem half_disjoint (x : Site n) : Disjoint (half x true) (half x false) := by
  refine disjoint_left.mpr fun a ha hb => ?_
  have h₁ : x = src a := (mem_filter.mp ha).2
  have h₂ : x = dst a := (mem_filter.mp hb).2
  exact src_ne_dst a (h₁.symm.trans h₂)

theorem count_pair {R : Type} [AddCommMonoid R] (x : Site n) (f : Arc n → R) :
    ∑ a ∈ near x, f a = ∑ a ∈ half x true, (f a + f (rev a)) := by
  rw [near_both,sum_union (half_disjoint x),reverse_half,
    sum_image (Function.Involutive.injective rev_rev).injOn,sum_add_distrib]

def cleared (s : Frame n d) (a : Arc n) := (s (a,clear)).1
def loadAt (s : Frame n d) (a : Arc n) := cleared s a + cleared s (rev a)

theorem pair_clear (s : Frame n d) (a : Arc n) :
    let z := groupSlots n d (tone s clear) a.1
    z.1.1+z.2.1 = loadAt s a := by
  rcases a with ⟨e,b⟩
  cases b
  · rfl
  exact Nat.add_comm _ _

theorem arc_count (s : Frame n d) (a : Arc n) : darkAt s a + cleared s a = nAt s a := by
  rw [add_comm]
  exact add_sum_erase univ (fun k => (s (a,k)).1) (mem_univ clear)

theorem count_dark (s : Frame n d) (x : Site n) :
    dark x s + ∑ a ∈ half x true, loadAt s a = countNear x s := by
  change dark x s + (∑ a ∈ half x true, (cleared s a+cleared s (rev a))) = _
  rw [← count_pair,dark,countNear,← sum_add_distrib]
  exact sum_congr rfl fun a _ => arc_count s a

theorem dark_le_near (x : Site n) (s : Frame n d) : dark x s ≤ countNear x s := by
  rw [← count_dark]
  exact Nat.le_add_right ..

end QXY.Weave
