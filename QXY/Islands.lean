module

public import QXY.RayScale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Selecting separated groups by a vacant annulus. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Ray

variable {n j : ℕ} {X : Finset (Site n)} {c x y : Site n}

def vacant (j : ℕ) (X : Finset (Site n)) (c : Site n) :=
  ∀ x ∈ X, dist c x ≤ horizon j → dist c x ≤ radius j

def Candidate (j : ℕ) (X A : Finset (Site n)) :=
  Spread j A ∧ ∀ c ∈ A, c ∈ X ∧ vacant j X c

theorem select (j : ℕ) (X : Finset (Site n)) :
    ∃ A, Candidate j X A ∧ ∀ B, Candidate j X B → B.card ≤ A.card := by
  let s := univ.filter (Candidate j X)
  have hs : s.Nonempty := ⟨∅,by simp [s,Candidate,Spread]⟩
  obtain ⟨A,hA,h⟩ := exists_max_image s Finset.card hs
  exact ⟨A,(mem_filter.mp hA).2,fun B hB => h B (mem_filter.mpr ⟨mem_univ _,hB⟩)⟩

def leaders (j : ℕ) (X : Finset (Site n)) := (select j X).choose

theorem lead_ok (j : ℕ) (X : Finset (Site n)) : Candidate j X (leaders j X) :=
  (select j X).choose_spec.1

theorem spread (j : ℕ) (X : Finset (Site n)) : Spread j (leaders j X) :=
  (lead_ok j X).1

theorem lead_member (hc : c ∈ leaders j X) : c ∈ X := ((lead_ok j X).2 c hc).1

theorem lead_vacant (hc : c ∈ leaders j X) : vacant j X c := ((lead_ok j X).2 c hc).2

theorem cover_vacant (hx : x ∈ X) (hv : vacant j X x) :
    ∃ c ∈ leaders j X, dist c x ≤ radius j := by
  by_contra! h
  let A := leaders j X
  have hg : ∀ y ∈ A, horizon j < dist y x := fun y hy =>
    lt_of_not_ge (fun he => (h y hy).not_ge (lead_vacant hy x hx he))
  have hn : x ∉ A := fun ha => (h x ha).not_ge (by simp)
  have hh : Candidate j X (insert x A) := by
    refine ⟨?_,?_⟩
    · intro u hu v hv hne
      rcases mem_insert.mp hu with he|h₁ <;> rcases mem_insert.mp hv with hf|h₂
      · exact (hne (he.trans hf.symm)).elim
      · rw [he,dist_symm]
        have := hg _ h₂
        omega
      · rw [hf]
        have := hg _ h₁
        omega
      exact spread j X u h₁ v h₂ hne
    intro y hy
    rcases mem_insert.mp hy with rfl|hy
    · exact ⟨hx,hv⟩
    exact (lead_ok j X).2 _ hy
  exact (card_lt_card (ssubset_insert hn)).not_ge ((select j X).choose_spec.2 _ hh)

def untouched (j : ℕ) (X : Finset (Site n)) :=
  X.filter (fun x => ∀ c ∈ leaders j X, radius j < dist c x)

def remain (j : ℕ) (X F : Finset (Site n)) :=
  X.filter (fun x => ∀ c ∈ leaders j X, dist c x ≤ radius j → c ∈ F)

theorem remain_sub (j : ℕ) (X F : Finset (Site n)) : remain j X F ⊆ X :=
  filter_subset _ _

theorem untouched_sub (j : ℕ) (X F : Finset (Site n)) : untouched j X ⊆ remain j X F := by
  intro x hx
  obtain ⟨h₁,h₂⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨h₁,fun c hc h => False.elim ((h₂ c hc).not_ge h)⟩

theorem failed_member {F : Finset (Site n)} (hc : c ∈ leaders j X) (hf : c ∈ F) :
    c ∈ remain j X F := by
  refine mem_filter.mpr ⟨lead_member hc,?_⟩
  intro y hy hd
  by_cases h : y = c
  · exact h.symm ▸ hf
  have := spread j X y hy c hc h
  have := margin j
  omega

theorem uncovered_far (hc : c ∈ leaders j X) (hx : x ∈ untouched j X) :
    horizon j < dist c x :=
  lt_of_not_ge fun he => ((mem_filter.mp hx).2 c hc).not_ge
    (lead_vacant hc x (mem_filter.mp hx).1 he)

theorem covered_or (j : ℕ) (hx : x ∈ X) :
    x ∈ untouched j X ∨ ∃ c ∈ leaders j X, dist c x ≤ radius j := by
  by_cases h : x ∈ untouched j X
  · exact .inl h
  simp only [untouched,mem_filter,hx,true_and,not_forall,not_lt] at h
  obtain ⟨c,hc,he⟩ := h
  exact .inr ⟨c,hc,he⟩

end QXY.Ray
