module

public import QXY.Unpin
public import QXY.StarStep
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! At a separated center a single successful translation removes the integer constraint. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Rough

open QXY.Ray

variable {n : ℕ}

def square (n d : ℕ) : Vicinity (Site n) where
  G x y := dist x y ≤ d
  refl _ := by simp
  symm _ _ h := by rwa [dist_symm]

def solo (d : ℕ) (X : Finset (Site n)) := X.filter (alone (square n d).G X)

theorem solo_far {d : ℕ} {X : Finset (Site n)} {x y : Site n}
    (h : x ∈ solo d X) (hy : y ∈ X) (hne : x ≠ y) : d < dist x y :=
  lt_of_not_ge fun h' => hne ((mem_filter.mp h).2 y hy h')

theorem isolated (d : ℕ) (X : Finset (Site n)) : Apart d (solo d X) :=
  fun _ hx _ hy => solo_far hx (mem_filter.mp hy).1

structure Layer where
  r : ℕ
  d : ℕ
  b : ℕ
  E : ℝ
  q : Chance
  outer : r ≤ b
  apart : b+b ≤ d+1

variable {w : Layer} {M : Ground n} {R : Rules} {X F : Finset (Site n)}
  {L : List (Site n)} {x : Site n} {p q : ℝ}

def Tests (w : Layer) (n : ℕ) (R : Rules) := ∀ c : Site n, ∃ f a,
  Patch c a w.b w.E f ∧ Admits R f ∧ StillAt f c w.r ∧ f (pick c) = 1

structure Marked (w : Layer) (R : Rules) (X F : Finset (Site n)) (L : List (Site n))
    (f : Plane → ℝ) : Prop where
  old : R f
  quiet : ∀ y ∈ X, StillAt f y w.r
  pin : ∀ y ∈ X, (y ∉ solo w.d X ∨ y ∈ L) → Whole f (pick y)
  held : ∀ y ∈ solo w.d X, y ∈ F → Pin f y w.b

theorem admit_test {f : Plane → ℝ} {a : ℕ} (hx : x ∈ solo w.d X)
    (hL : x ∉ L) (hF : x ∉ F) (hf : Patch x a w.b w.E f)
    (hr : Admits R f) (hs : StillAt f x w.r) : Admits (Marked w R X F L) f := by
  have hz (y) (hy : y ∈ X) (hne : x ≠ y) : Admits (fun g => Pin g y w.b) f := by
    have hh := hf.zero (show w.b+w.b ≤ dist x y by have := solo_far hx hy hne; have := w.apart; omega)
    exact pin_admits hh.1 hh.2
  have hv : ∀ y ∈ X, StillAt f y w.r := by
    intro y hy
    by_cases he : x = y
    · exact he ▸ hs
    exact ((hz _ hy he).1.shrink w.outer).1
  have he (y) (hy : y ∈ X) (ha : y ∉ solo w.d X ∨ y ∈ L) : f (pick y) = 0 := by
    have hn : x ≠ y := by rintro rfl; exact hL (ha.resolve_left (not_not.mpr hx))
    exact (hf.zero (show w.b+w.b ≤ dist x y by have := solo_far hx hy hn; have := w.apart; omega)).2
  have hm (y) (hy : y ∈ solo w.d X) (ha : y ∈ F) :=
    hz y (mem_filter.mp hy).1 (show x ≠ y from fun e => hF (e.symm ▸ ha))
  refine ⟨⟨hr.1,hv,fun y hy ha => ⟨0,by simp [he _ hy ha]⟩,fun y hy ha => (hm _ hy ha).1⟩,
    fun g hg u => ⟨hr.2 g hg.old _,fun y hy => still_sub (hg.quiet y hy) (hv y hy) _,?_,
      fun y hy ha => (hm _ hy ha).2 _ (hg.held y hy ha) _⟩⟩
  intro y hy ha
  obtain ⟨k,hk⟩ := hg.pin y hy ha
  exact ⟨k,by simp [he _ hy ha,hk]⟩

theorem try_one (test : Tests w n R) (pay : Pays M w.E w.q)
    (hL : x ∉ L) (hF : x ∉ F) (h : Can M (Marked w R X F L) p)
    (k : Can M (Marked w R X (insert x F) L) q) :
    Can M (Marked w R X F (x::L)) (blend w.q p q) := by
  by_cases hx : x ∈ solo w.d X
  · obtain ⟨f,a,hf,hr,hs,ho⟩ := test x
    have ht : Can M (fun g => Marked w R X F L g ∧ StillAt g x w.r) p :=
      h.weaken fun _ _ hg => ⟨hg,hg.quiet _ (mem_filter.mp hx).1⟩
    have hu : Can M (fun g => Marked w R X F L g ∧ Pin g x w.b) q :=
      k.weaken fun _ _ hg => ⟨⟨hg.old,hg.quiet,hg.pin,
        fun y hy ha => hg.held y hy (mem_insert_of_mem ha)⟩,hg.held x hx (mem_insert_self ..)⟩
    have hh := unpin pay hf (admit_test hx hL hF hf hr hs) w.outer hs ho ht hu
    refine hh.weaken fun _ _ hg => ⟨hg.1.old,hg.1.quiet,?_,hg.1.held⟩
    intro y hy ha
    by_cases he : y = x
    · subst y; exact hg.2.2
    exact hg.1.pin y hy (ha.imp_right (fun h => (List.mem_cons.mp h).resolve_left he))
  have hm : ∀ y ∈ X, y ∉ solo w.d X ∨ y ∈ x::L → y ∉ solo w.d X ∨ y ∈ L := by
    intro y _ hy
    rcases hy with ha|ha
    · exact Or.inl ha
    rcases List.mem_cons.mp ha with rfl|ha
    · exact Or.inl hx
    exact Or.inr ha
  exact (h.weaken (S := Marked w R X F (x::L)) fun _ _ hg => ⟨hg.old,hg.quiet,
    fun y hy ha => hg.pin _ hy (hm y hy ha),hg.held⟩).combine w.q
    (k.weaken fun _ _ hg => ⟨hg.old,hg.quiet,fun y hy ha => hg.pin _ hy (hm y hy ha),
      fun y hy ha => hg.held _ hy (mem_insert_of_mem ha)⟩)

end QXY.Rough
