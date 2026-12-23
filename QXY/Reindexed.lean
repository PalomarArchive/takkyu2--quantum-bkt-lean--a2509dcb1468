module

public import QXY.ClusterStep
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Index the random trials by the original centers even when the support is shifted. -/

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

def selected (A : Finset (Site n)) (s : Site n → Site n) (F : Finset (Site n)) :=
  (F ∩ A).image s

def todo (A : Finset (Site n)) (s : Site n → Site n) (l : List (Site n)) :=
  (l.filter fun x => decide (x ∈ A)).map s

theorem selected_mem (hi : Set.InjOn s A) (hx : x ∈ A) :
    s x ∈ selected A s F ↔ x ∈ F := by
  refine ⟨fun h => ?_,fun h => mem_image_of_mem _ (mem_inter.mpr ⟨h,hx⟩)⟩
  obtain ⟨y,hy,he⟩ := mem_image.mp h
  obtain ⟨hf,hy⟩ := mem_inter.mp hy
  exact hi hy hx he ▸ hf

theorem reindexed (ht : Loaded M U G (A.image s) r h t)
    (hc : Control n D E K U) (hi : Set.InjOn s A) (hs : Apart k (A.image s))
    (hh : h+m ≤ k+1) (hm : r ≤ m) (hd : h+D ≤ m+1)
    (endgame : ∀ Y, Plan M U (Buffered G (A.image s) (selected A s Y) [] r m) (P Y))
    (l : List (Site n)) (hl : l.Nodup) (hf : ∀ y ∈ l, y ∉ F) :
    Plan M U (Buffered G (A.image s) (selected A s F) (todo A s l) r m)
      (coins t l (fun Y => P (F ∪ Y))) := by
  induction l generalizing F with
  | nil => rw [coins_nil,union_empty]; exact endgame _
  | cons x l ih =>
    obtain ⟨hx,hn⟩ := List.nodup_cons.mp hl
    have hv : ∀ y ∈ l, y ∉ F := fun y hy => hf y (List.mem_cons_of_mem _ hy)
    have h₁ := ih hn hv
    have h₂ := ih (F:=insert x F) hn fun y hy => by
      have hne : y ≠ x := fun he => hx (he ▸ hy)
      simp [hne,hv y hy]
    rw [coins_cons]
    by_cases ha : x ∈ A
    · have hu : s x ∉ todo A s l := by
        intro h
        obtain ⟨y,hy,he⟩ := List.mem_map.mp h
        obtain ⟨hl',hy⟩ := List.mem_filter.mp hy
        exact hx (hi (of_decide_eq_true hy) ha he ▸ hl')
      have he : todo A s (x::l) = s x :: todo A s l := by simp [todo,ha]
      have he' : selected A s (insert x F) = insert (s x) (selected A s F) := by
        rw [selected,insert_inter_of_mem ha,image_insert]
        rfl
      rw [he]
      apply ht.single hc hs hh hm hd hu (fun h => hf x (List.mem_cons_self ..)
        ((selected_mem hi ha).mp h)) h₁
      rw [← he']
      simpa only [insert_eq_union] using h₂
    have he : todo A s (x::l) = todo A s l := by simp [todo,ha]
    have he' : selected A s (insert x F) = selected A s F := by
      rw [selected,insert_inter_of_notMem ha]; rfl
    rw [he]
    apply h₁.blend
    rw [← he']
    simpa only [insert_eq_union] using h₂

theorem release (ht : Loaded M U G (A.image s) r h t)
    (hc : Control n D E K U) (hi : Set.InjOn s A) (hs : Apart k (A.image s))
    (hh : h+m ≤ k+1) (hm : r ≤ m) (hd : h+D ≤ m+1)
    (endgame : ∀ Y, Plan M U (Buffered G (A.image s) (selected A s Y) [] r m) (P Y)) :
    Plan M U (Region G (A.image s) r) (coins t univ.toList P) := by
  have he := reindexed (F:=∅) ht hc hi hs hh hm hd endgame univ.toList (nodup_toList _) (by simp)
  simp only [empty_union] at he
  refine he.weaken fun f _ h => ⟨h.old,fun y hy => ⟨h.still y hy,h.todo y hy ?_⟩⟩
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
  exact List.mem_map.mpr ⟨x,by simp [hx],rfl⟩

end QXY.Cluster
