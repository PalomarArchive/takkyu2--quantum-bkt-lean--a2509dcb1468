module

public import QXY.ClusterPrice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Assign every non-isolated point to a star and every remaining neighbor of a large block to that block. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Cluster

open QXY.Ray QXY.Rough

open QXY.Rings

variable {n d r k h D m : ℕ} {x y z : Site n} {A B F : Finset (Site n)}
variable {u v : Plane} {s : Site n → Site n}

def TestSite (d : ℕ) (A B : Finset (Site n)) (x : Site n) :=
  x ∈ solo d A ∧ ∀ y ∈ B, d < dist x y

def trials (d : ℕ) (A B : Finset (Site n)) := univ.filter (TestSite d A B)

def held (d : ℕ) (A B F : Finset (Site n)) :=
  A.filter fun x => ¬TestSite d A B x ∨ x ∈ F

def group (d : ℕ) (A : Finset (Site n)) := (square n d).group A

structure Leader (d : ℕ) (A B : Finset (Site n)) (x : Site n) (i : Label n) : Prop where
  lone : TestSite d A B x → i = .inl x
  near : x ∈ solo d A → ¬TestSite d A B x → ∃ y ∈ B, dist x y ≤ d ∧ i = .inr y
  busy : x ∉ solo d A → ∃ y ∈ group d A, dist y x ≤ d ∧ i = .inl y ∧ (x ∈ group d A → x = y)

theorem leaders_exist (d : ℕ) (A B : Finset (Site n)) :
    ∃ l : Site n → Label n, ∀ x ∈ A, Leader d A B x (l x) := by
  suffices ∀ x, ∃ y, x ∈ A → Leader d A B x y by
    choose l hl using this
    exact ⟨l,hl⟩
  intro x
  by_cases ha : x ∈ A
  · by_cases hh : x ∈ solo d A
    · by_cases ht : TestSite d A B x
      · exact ⟨.inl x,fun _ => ⟨fun _ => rfl,fun _ h => (h ht).elim,fun h => (h hh).elim⟩⟩
      have he : ¬∀ y ∈ B, d < dist x y := fun h => ht ⟨hh,h⟩
      push Not at he
      obtain ⟨y,hy,hd⟩ := he
      exact ⟨.inr y,fun _ => ⟨fun h => (ht h).elim,fun _ _ => ⟨y,hy,hd,rfl⟩,fun h => (h hh).elim⟩⟩
    obtain ⟨y,hy,hd,he⟩ : ∃ y ∈ group d A, dist y x ≤ d ∧ (x ∈ group d A → x = y) := by
      by_cases h : x ∈ group d A
      · exact ⟨x,h,by simp,fun _ => rfl⟩
      obtain ⟨y,hy,hd⟩ := ((square n d).cover A).2 x ha
      exact ⟨y,hy,hd,fun hx => (h hx).elim⟩
    exact ⟨.inl y,fun _ =>
      ⟨fun h => (hh h.1).elim,fun h => (hh h).elim,fun _ => ⟨y,hy,hd,rfl,he⟩⟩⟩
  exact ⟨.inl x,fun hx => (ha hx).elim⟩

def leader (d : ℕ) (A B : Finset (Site n)) := (leaders_exist d A B).choose
theorem leader_spec (hx : x ∈ A) : Leader d A B x (leader d A B x) :=
  (leaders_exist d A B).choose_spec _ hx

def nodes (d : ℕ) (A B F : Finset (Site n)) :=
  (held d A B F).image (leader d A B) ∪ B.image Sum.inr

theorem big_child (hx : x ∈ held d A B F) (he : leader d A B x = .inr y) :
    y ∈ B ∧ dist y x ≤ d ∧ ¬TestSite d A B x := by
  have hl := leader_spec (B:=B) (d:=d) (mem_filter.mp hx).1
  have ht : ¬ TestSite d A B x := fun h => Sum.inl_ne_inr ((hl.lone h).symm.trans he)
  by_cases hs : x ∈ solo d A
  · obtain ⟨z,hz,hd,hz'⟩ := hl.near hs ht
    obtain rfl := Sum.inr.inj (he.symm.trans hz')
    exact ⟨hz,by rwa [dist_symm],ht⟩
  obtain ⟨_,_,_,hv,_⟩ := hl.busy hs
  exact (Sum.inl_ne_inr (hv.symm.trans he)).elim

theorem small_child (hx : x ∈ held d A B F) (he : leader d A B x = .inl y) :
    dist y x ≤ d ∧ (TestSite d A B x → x = y) ∧
      (¬TestSite d A B x → y ∈ group d A ∧ x ∉ solo d A) := by
  have hl := leader_spec (B:=B) (d:=d) (mem_filter.mp hx).1
  have ht (h : TestSite d A B x) : x = y := Sum.inl.inj ((hl.lone h).symm.trans he)
  by_cases hh : TestSite d A B x
  · exact ⟨by simp [ht hh],ht,fun h => (h hh).elim⟩
  have hs : x ∉ solo d A := by
    intro hs
    obtain ⟨_,_,_,he'⟩ := hl.near hs hh
    exact Sum.inl_ne_inr (he.symm.trans he')
  obtain ⟨z,hz,hd,hz',_⟩ := hl.busy hs
  obtain rfl := Sum.inl.inj (he.symm.trans hz')
  exact ⟨hd,ht,fun _ => ⟨hz,hs⟩⟩

theorem big_node : Sum.inr x ∈ nodes d A B F ↔ x ∈ B := by
  refine ⟨fun h => ?_,fun h => mem_union_right _ (mem_image_of_mem _ h)⟩
  rcases mem_union.mp h with h|h
  · obtain ⟨_,hu,he⟩ := mem_image.mp h
    exact (big_child hu he).1
  simpa using h

theorem small_node (hx : Sum.inl x ∈ nodes d A B F) :
    x ∈ held d A B F ∧ leader d A B x = .inl x ∧
      (TestSite d A B x ∨ ∃ y ∈ held d A B F, leader d A B y = .inl x ∧ x ≠ y) := by
  have hm := (mem_union.mp hx).resolve_right (by simp)
  obtain ⟨y,hy,he⟩ := mem_image.mp hm
  obtain ⟨hv,ht,hc⟩ := small_child hy he
  by_cases hs : TestSite d A B y
  · obtain rfl := ht hs
    exact ⟨hy,he,.inl hs⟩
  obtain ⟨hg,hu⟩ := hc hs
  have hA := ((square n d).cover A).1 hg
  have hn : x ∉ solo d A := by
    intro hx
    have he : x = y := (mem_filter.mp hx).2 y (mem_filter.mp hy).1 hv
    exact hu (he ▸ hx)
  have hl := leader_spec (d:=d) (B:=B) hA
  obtain ⟨z,_,_,hz,h₀⟩ := hl.busy hn
  refine ⟨mem_filter.mpr ⟨hA,.inl (fun h => hn h.1)⟩,by rw [hz,← h₀ hg],.inr ?_⟩
  have ha : ¬alone (square n d).G A x := fun h => hn (mem_filter.mpr ⟨hA,h⟩)
  obtain ⟨v,hv,hg',hd,he'⟩ := ((square n d).best A).witness
    (square n d).refl (square n d).symm hg ha
  have hv' : v ∉ solo d A := fun hh =>
    hg' (by rw [(mem_filter.mp hh).2 x hA ((square n d).symm _ _ hd)]; exact hg)
  refine ⟨v,mem_filter.mpr ⟨hv,.inl (fun h => hv' h.1)⟩,?_,fun h => hg' (h ▸ hg)⟩
  obtain ⟨u,hu,hd,he,_⟩ := (leader_spec (d:=d) (B:=B) hv).busy hv'
  rwa [he' u hu hd] at he

end QXY.Cluster
