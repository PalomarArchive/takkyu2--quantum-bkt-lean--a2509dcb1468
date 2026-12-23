module

public import QXY.Isolated
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Gather non-isolated pins at a minimum set of centers and enlarge their squares. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Rough

open QXY.Ray

variable {n r : ℕ} {w : Layer} {M : Ground n} {R S : Rules} {A F : Finset (Site n)}
  {P : Finset (Site n) → ℝ}

def Region (R : Rules) (A : Finset (Site n)) (r : ℕ) (f : Plane → ℝ) :=
  R f ∧ pins A r f

theorem finish_stage (hr : w.r+w.d ≤ r)
    (hs : ∀ f, S f → R f ∧ ∀ x ∈ solo w.d A, StillAt f x w.r)
    (h : ∀ X, Can M (Region S X r) (P X)) :
    Can M (Marked w R A F []) (P ((square n w.d).keep A F)) := by
  have hm (f : Plane → ℝ) (hf : Direction n f)
      (hg : pins ((square n w.d).keep A F) r f)
      (y : Site n) (hy : y ∈ A) (he : y ∉ solo w.d A ∨ y ∈ F) : Pin f y w.r := by
    have he' : ¬alone (square n w.d).G A y ∨ y ∈ F :=
      he.imp_left (fun h' hₐ => h' (mem_filter.mpr ⟨hy,hₐ⟩))
    obtain ⟨v,hv,hd⟩ := (square n w.d).reassign A F hy he'
    change dist v y ≤ w.d at hd
    exact (hg v hv).covers hf (by omega)
  refine (h _).weaken fun f hf hg => ⟨(hs f hg.1).1,?_,?_,?_⟩
  · intro y hy
    by_cases he : y ∈ solo w.d A
    · exact (hs f hg.1).2 y he
    exact (hm f hf hg.2 y hy (Or.inl he)).1
  · intro y hy he
    exact (hm f hf hg.2 y hy (Or.inl (he.resolve_right (by simp)))).2
  intro y hy he
  obtain ⟨h₁,h₂⟩ := mem_filter.mp hy
  obtain ⟨v,hv,hd⟩ := (square n w.d).reassign A F h₁ (Or.inr he)
  have hv' := (square n w.d).keep_sub A F hv
  have e := h₂ _ hv' ((square n w.d).symm _ _ hd)
  subst v
  exact (hg.2 y hv).shrink (by have := w.apart; omega)

theorem gather_list (test : Tests w n R) (pay : Pays M w.E w.q)
    (hr : w.r+w.d ≤ r)
    (hs : ∀ f, S f → R f ∧ ∀ x ∈ solo w.d A, StillAt f x w.r)
    (h : ∀ X, Can M (Region S X r) (P X))
    (L : List (Site n)) (hn : L.Nodup) (hf : ∀ x ∈ L, x ∉ F) :
    Can M (Marked w R A F L) (coins w.q L (fun G => P ((square n w.d).keep A (F ∪ G)))) := by
  induction L generalizing F with
  | nil =>
    rw [coins_nil,union_empty]
    exact finish_stage hr hs h
  | cons x L ih =>
    obtain ⟨hx,hn⟩ := List.nodup_cons.mp hn
    have hk : ∀ y ∈ L, y ∉ F := fun y hy => hf y (List.mem_cons_of_mem _ hy)
    rw [coins_cons]
    refine try_one test pay hx (hf x (List.mem_cons_self ..)) (ih hn hk) ?_
    simp only [insert_eq_union]
    refine ih hn fun y hy => ?_
    have hne : y ≠ x := fun e => hx (e ▸ hy)
    simp [hne,hk y hy]

theorem gather (test : Tests w n R) (pay : Pays M w.E w.q) (hr : w.r+w.d ≤ r)
    (hs : ∀ f, S f → R f ∧ ∀ x ∈ solo w.d A, StillAt f x w.r)
    (h : ∀ X, Can M (Region S X r) (P X)) :
    Can M (Region R A w.r) ((square n w.d).kernel A w.q P) := by
  have hc := gather_list (F := ∅) test pay hr hs h univ.toList (nodup_toList _) (by simp)
  simp only [empty_union] at hc
  unfold Vicinity.kernel Mean.map Mean.bind
  simp only [atom]
  convert hc.weaken (S := Region R A w.r) (fun _ _ hg => ⟨hg.old,fun y hy =>
    ⟨hg.quiet _ hy,hg.pin _ hy (Or.inr (by simp))⟩⟩) using 1
  congr 2
  apply Subsingleton.elim

end QXY.Rough
