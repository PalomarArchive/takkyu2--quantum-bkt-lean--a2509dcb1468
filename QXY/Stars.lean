module

public import QXY.RollMoment
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Dominating stars with a distinct private witness for every non-isolated center. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Rough

variable {X : Type} (G : X → X → Prop) (A C : Finset X)

def Covers := C ⊆ A ∧ ∀ y ∈ A, ∃ x ∈ C, G x y

def alone (x : X) := ∀ y ∈ A, G x y → x = y

def unattended := A.filter (alone G A)

def Best := Covers G A C ∧ ∀ B, Covers G A B →
  C.card ≤ B.card ∧ (B.card ≤ C.card → (unattended G C).card ≤ (unattended G B).card)

theorem best_exists (hr : ∀ x, G x x) : ∃ B, Best G A B := by
  let S := A.powerset.filter (Covers G A)
  have hs : ∀ B, B ∈ S ↔ Covers G A B := fun B => by
    rw [mem_filter,mem_powerset]
    exact and_iff_right_of_imp (fun h => h.1)
  obtain ⟨B,hB,hm⟩ := exists_min_image S card
    ⟨A,(hs A).mpr ⟨Subset.rfl,fun y hy => ⟨y,hy,hr y⟩⟩⟩
  obtain ⟨T,hT,ht⟩ := exists_min_image (S.filter fun c => c.card ≤ B.card)
    (fun c => (unattended G c).card) ⟨B,mem_filter.mpr ⟨hB,le_rfl⟩⟩
  obtain ⟨ht₁,ht₂⟩ := mem_filter.mp hT
  refine ⟨T,(hs T).mp ht₁,fun B' h => ?_⟩
  have h' := (hs _).mpr h
  exact ⟨ht₂.trans (hm _ h'),fun hb => ht _ (mem_filter.mpr ⟨h',hb.trans ht₂⟩)⟩

variable {G A C} {x y : X}

theorem Best.own (h : Best G A C) (hx : x ∈ C) :
    ∃ y ∈ A, G x y ∧ ∀ z ∈ C, G z y → z = x := by
  by_contra! hn
  have hc : Covers G A (C.erase x) := by
    refine ⟨(erase_subset ..).trans h.1.1,?_⟩
    intro y hy
    obtain ⟨z,hz,hzy⟩ := h.1.2 y hy
    by_cases he : z = x
    · obtain ⟨u,hu,huy,hne⟩ := hn y hy (he ▸ hzy)
      exact ⟨u,mem_erase.mpr ⟨hne,hu⟩,huy⟩
    exact ⟨z,mem_erase.mpr ⟨he,hz⟩,hzy⟩
  exact (card_erase_lt_of_mem hx).not_ge (h.2 _ hc).1

theorem Best.witness (hr : ∀ x, G x x) (hs : ∀ x y, G x y → G y x) (h : Best G A C)
    (hx : x ∈ C) (ha : ¬ alone G A x) :
    ∃ y ∈ A, y ∉ C ∧ G x y ∧ ∀ z ∈ C, G z y → z = x := by
  by_contra! hn
  obtain ⟨y,hy,hxy,hy'⟩ := h.own hx
  have hc : y ∈ C := by
    by_contra hg
    obtain ⟨z,hz,hzy,he⟩ := hn _ hy hg hxy
    exact he (hy' _ hz hzy)
  have he := hy' _ hc (hr y)
  subst y
  have hi : alone G C x := fun z hz hz' => (hy' _ hz (hs _ _ hz')).symm
  unfold alone at ha
  push Not at ha
  obtain ⟨y,hy,hxy,hn₁⟩ := ha
  have hny : y ∉ C := fun hm => hn₁ (hi _ hm hxy)
  obtain ⟨z,hz,hzy,hzx⟩ := hn y hy hny hxy
  let B := insert y (C.erase x)
  have hb : Covers G A B := by
    refine ⟨insert_subset hy ((erase_subset ..).trans h.1.1),?_⟩
    intro u hu
    by_cases hux : u = x
    · exact ⟨y,mem_insert_self ..,hux.symm ▸ hs x y hxy⟩
    by_cases huc : u ∈ C
    · exact ⟨u,mem_insert_of_mem (mem_erase.mpr ⟨hux,huc⟩),hr u⟩
    obtain ⟨v,hv,hvu⟩ := h.1.2 _ hu
    by_cases hvx : v = x
    · obtain ⟨w,hw,hwu,hwx⟩ := hn _ hu huc (hvx ▸ hvu)
      exact ⟨w,mem_insert_of_mem (mem_erase.mpr ⟨hwx,hw⟩),hwu⟩
    exact ⟨v,mem_insert_of_mem (mem_erase.mpr ⟨hvx,hv⟩),hvu⟩
  have hcard : B.card ≤ C.card := (card_insert_le ..).trans
    (by have := card_erase_lt_of_mem hx; omega)
  have hnB : unattended G B ⊆ (unattended G C).erase x := by
    intro u hu
    obtain ⟨hm,ha⟩ := mem_filter.mp hu
    rcases mem_insert.mp hm with he|he
    · subst u
      have ey : y = z := ha z (mem_insert_of_mem (mem_erase.mpr ⟨hzx,hz⟩)) (hs _ _ hzy)
      exact (hny (ey.symm ▸ hz)).elim
    obtain ⟨hu₁,hu₂⟩ := mem_erase.mp he
    refine mem_erase.mpr ⟨hu₁,mem_filter.mpr ⟨hu₂,fun v hv huv => ?_⟩⟩
    by_cases hvx : v = x
    · exact hvx.symm ▸ (hy' u hu₂ (hvx ▸ huv))
    exact ha v (mem_insert_of_mem (mem_erase.mpr ⟨hvx,hv⟩)) huv
  exact (card_erase_lt_of_mem (mem_filter.mpr ⟨hx,hi⟩)).not_ge
    (((h.2 B hb).2 hcard).trans (card_le_card hnB))

end QXY.Rough
