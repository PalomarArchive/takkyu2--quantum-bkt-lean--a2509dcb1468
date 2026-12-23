module

public import QXY.Buffered
public import QXY.JointPass
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Count unordered displacement vectors and orient pairs on the torus. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Cluster

open QXY.Ray QXY.Rough

open QXY.Rings

variable {n d r k h D m : ℕ} {x y z : Site n} {A B F : Finset (Site n)}
variable {u v : Plane} {s : Site n → Site n}

def precedes (u v : Plane) := u.1 < v.1 ∨ u.1 = v.1 ∧ u.2 < v.2
def forward (d : ℕ) := (tile d).filter (precedes 0)
def leaves (d : ℕ) := (tile d ×ˢ tile d).filter fun p => precedes p.1 p.2

def volume (d : ℕ) := (2*d+1)^2

theorem precedes_asymm (h : precedes u v) : ¬precedes v u := by unfold precedes at *; omega

theorem ordered_pair (h : u ≠ v) : precedes u v ∨ precedes v u := by
  simp [Prod.ext_iff] at h
  unfold precedes
  omega

theorem tile_card (d : ℕ) : (tile d).card = volume d := by
  rw [tile,card_product,Int.card_Icc,volume,sq]
  congr 1 <;> omega

theorem card_twice {I : Type} (s t : Finset I) (f : I → I) (hi : Function.Injective f)
    (h : s ⊆ t) (k : ∀ x ∈ s, f x ∈ t) (hd : ∀ x ∈ s, f x ∉ s) :
    2*s.card ≤ t.card := by
  have hf : s.image f ⊆ t := image_subset_iff.mpr k
  have he : Disjoint (s.image f) s := by
    rw [disjoint_left]
    intro x hx
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
    exact hd u hu
  have hb := card_le_card (union_subset hf h)
  rwa [card_union_of_disjoint he,card_image_of_injective _ hi,← two_mul] at hb

theorem forward_count (d : ℕ) : 2*(forward d).card ≤ volume d := by
  rw [← tile_card]
  refine card_twice _ _ (fun x => -x) neg_injective (filter_subset ..) ?_ ?_
  · intro x hx
    simpa [in_tile,lev_eq] using (mem_filter.mp hx).1
  intro x hx h
  have ha := (mem_filter.mp hx).2
  have hb := (mem_filter.mp h).2
  simp only [precedes,Prod.fst_zero,Prod.snd_zero,Prod.fst_neg,Prod.snd_neg] at ha hb
  omega

theorem leaves_count (d : ℕ) : 2*(leaves d).card ≤ volume d * volume d := by
  rw [← tile_card,← card_product]
  refine card_twice _ _ Prod.swap Prod.swap_injective (filter_subset ..) ?_ ?_
  · exact fun _ h => mem_product.mpr (mem_product.mp (mem_filter.mp h).1).symm
  exact fun _ hx h => precedes_asymm (mem_filter.mp hx).2 (mem_filter.mp h).2

theorem nearby (h : dist x y ≤ d) :
    ∃ u ∈ tile d, x + project n u = y := by
  obtain ⟨v,hv,he⟩ := dist_lift (pick x) y
  rw [project_pick] at he
  exact ⟨v-pick x,in_tile.mpr (by rw [lev_sep,sep_symm,he]; exact h),by
    rw [map_sub,project_pick,add_sub_cancel,hv]⟩

theorem directed (h : dist x y ≤ d) (hne : x ≠ y) :
    ∃ u ∈ forward d, x + project n u = y ∨ y + project n u = x := by
  obtain ⟨u,hu,hv⟩ := nearby h
  have hn : (0:Plane) ≠ u := by rintro rfl; simp [hne] at hv
  rcases ordered_pair hn with he|he
  · exact ⟨u,mem_filter.mpr ⟨hu,he⟩,.inl hv⟩
  refine ⟨-u,mem_filter.mpr ⟨by simpa [in_tile,lev_eq] using hu,?_⟩,.inr ?_⟩
  · simp [precedes] at he ⊢; omega
  rw [← hv,map_neg,add_neg_cancel_right]

end QXY.Cluster
