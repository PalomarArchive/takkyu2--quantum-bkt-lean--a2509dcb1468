module

public import QXY.HalfTile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Round midpoints after allowing each original center a one-sided displacement. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Cluster

open QXY.Ray QXY.Rough

open QXY.Rings

variable {n d r k h D m : ℕ} {x y z : Site n} {A B F : Finset (Site n)}
variable {u v : Plane} {s : Site n → Site n}

def Small (k : ℕ) (v : Plane) :=
    0 ≤ v.1 ∧ v.1 ≤ k ∧ 0 ≤ v.2 ∧ v.2 ≤ k

def Shift (k : ℕ) (s : Site n → Site n) :=
  ∀ x, ∃ v : Plane, Small k v ∧ s x + project n v = x

theorem shift_id (n : ℕ) : Shift 0 (id : Site n → Site n) :=
  fun x => ⟨0,by simp [Small],by simp⟩

theorem Shift.single (hs : Shift k s) (x : Site n) : dist (s x) x ≤ k := by
  obtain ⟨v,hv,he⟩ := hs x
  have h : project n (pick (s x)+v) = x := by rwa [proj_offset]
  refine (dist_le (project_pick _) h).trans ?_
  rw [sep_offset,lev_eq]
  unfold Small at hv
  omega

theorem Shift.space (hs : Shift k s) (x y : Site n) : dist x y ≤ dist (s x) (s y) + k := by
  obtain ⟨u,hu,he⟩ := hs x
  obtain ⟨v,hv,hf⟩ := hs y
  obtain ⟨z,hz,hh⟩ := dist_lift (pick (s x)) (s y)
  rw [project_pick] at hh
  have hx : project n (pick (s x)+u) = x := by rwa [proj_offset]
  have hy : project n (z+v) = y := by rwa [map_add,hz]
  refine (dist_le hx hy).trans ?_
  rw [← hh]
  simp only [sep,Prod.fst_add,Prod.snd_add]
  unfold Small at hu hv
  omega

def mid (k : ℕ) (v : Plane) : Plane := ((v.1-k)/2,(v.2-k)/2)
def start (k : ℕ) (z : Site n) (v : Plane) := z - project n (mid k v)
def stop (k : ℕ) (z : Site n) (v : Plane) := start k z v + project n v

theorem mid_bound (hv : v ∈ tile d) (hu : Small k u) (hm : d+k ≤ 2*m) :
    sep (mid k v) (-u) ≤ m ∧ sep (mid k v) (v-u) ≤ m := by
  rw [in_tile,lev_eq] at hv
  unfold Small at hu
  simp only [sep,mid,Prod.fst_neg,Prod.snd_neg,Prod.fst_sub,Prod.snd_sub]
  omega

theorem mid_covers (hs : Shift k s) (hv : v ∈ tile d) (hm : d+k ≤ 2*m)
    (z : Site n) :
    dist z (s (start k z v)) ≤ m ∧ dist z (s (stop k z v)) ≤ m := by
  have he : project n (pick (start k z v)+mid k v) = z := by
    rw [proj_offset,start,sub_add_cancel]
  constructor
  · obtain ⟨u,hu,he'⟩ := hs (start k z v)
    have hz : project n (pick (start k z v)+ -u) = s (start k z v) := by
      rw [proj_offset,map_neg,← sub_eq_add_neg,sub_eq_iff_eq_add]
      exact he'.symm
    refine (dist_le he hz).trans ?_
    rw [add_comm,add_comm (pick _),sep_add]
    exact (mid_bound hv hu hm).1
  obtain ⟨u,hu,he'⟩ := hs (stop k z v)
  have hz : project n (pick (start k z v)+(v-u)) = s (stop k z v) := by
    rw [proj_offset,map_sub,← add_sub_assoc,sub_eq_iff_eq_add,he']
    rfl
  refine (dist_le he hz).trans ?_
  rw [add_comm,add_comm (pick _),sep_add]
  exact (mid_bound hv hu hm).2

theorem find_mid (hd : dist x y ≤ d) (he : x ≠ y) (k : ℕ) :
    ∃ z v, v ∈ forward d ∧
      (start k z v = x ∧ stop k z v = y ∨ start k z v = y ∧ stop k z v = x) := by
  obtain ⟨v,hv,h⟩ := directed hd he
  rcases h with h|h
  · exact ⟨x+project n (mid k v),v,hv,.inl (by simp [stop,start,h])⟩
  exact ⟨y+project n (mid k v),v,hv,.inr (by simp [stop,start,h])⟩

end QXY.Cluster
