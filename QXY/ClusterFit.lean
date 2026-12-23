module

public import QXY.Grouping
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A geometric and combinatorial certificate for each node, valid under all admissible shifts. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Cluster

open QXY.Ray QXY.Rough

open QXY.Rings

variable {n d r k h D m : ℕ} {x y z : Site n} {A B F : Finset (Site n)}
variable {u v : Plane} {s : Site n → Site n}
variable {R b : ℕ} {i j : Label n}

def origin (i : Label n) := Sum.elim id id i
def radiusOf (R : ℕ) (i : Label n) := Sum.elim (fun _ => R) (fun _ => 2*R) i
def oldRadius (d r b : ℕ) (A B : Finset (Site n)) (x : Site n) :=
  if TestSite d A B x then b else r

def pool (A B F : Finset (Site n)) := (A.disjSum B).disjSum F

def owner (d : ℕ) (A B : Finset (Site n)) : Mark n → Label n :=
  Sum.elim (Sum.elim (leader d A B) Sum.inr) Sum.inl

structure Bounds (d k r b R : ℕ) : Prop where
  pair : d+k ≤ 2*(R-r)
  core : r ≤ R
  tall : 2*r ≤ R
  fail : b+k ≤ R

structure Fit (d k : ℕ) (A B F : Finset (Site n)) (i j : Label n) : Prop where
  pay : ∃ W ∈ catalog d k j, W ⊆ pool A B F ∧ ∀ w ∈ W, owner d A B w = i
  child : ∀ {r b R s}, Bounds d k r b R → Shift k s →
    ∀ y ∈ held d A B F, leader d A B y = i →
      dist (origin j) (s y) + oldRadius d r b A B y ≤ radiusOf R j
  big : ∀ {r b R}, Bounds d k r b R →
    ∀ y, i = .inr y → dist (origin j) y + 2*r ≤ radiusOf R j

theorem Shift.reach (hs : Shift k s) (hd : dist x y ≤ d) : dist x (s y) ≤ d+k := by
  have := dist_tri x y (s y)
  have he := hs.single y
  rw [dist_symm (s y) y] at he
  omega

theorem big_fit (hx : Sum.inr x ∈ nodes d A B F) (k : ℕ) :
    ∃ j, Fit d k A B F (.inr x) j := by
  have hb := big_node.mp hx
  by_cases ha : ∃ y ∈ held d A B F, leader d A B y = .inr x
  · obtain ⟨y,hy,he⟩ := ha
    have hv := (mem_filter.mp hy).1
    refine ⟨.inr x,⟨⟨_,record_attached (big_child hy he).2.1,?_,?_⟩,?_,?_⟩⟩
    · simp [pool,insert_subset_iff,large,small,hb,hv]
    · simp [owner,large,small,he]
    · intro r b R s ht hs v hyv h
      obtain ⟨_,hd,hv⟩ := big_child hyv h
      rw [oldRadius,ite_eq_right hv]
      change dist x (s v) + r ≤ 2*R
      have := hs.reach hd
      have := ht.pair
      have := ht.core
      omega
    intro r b R ht v h
    obtain rfl := Sum.inr.inj h
    change dist x x + 2*r ≤ 2*R
    rw [Ray.dist_self]
    have := ht.core; omega
  refine ⟨.inl x,⟨⟨{large x},mem_insert_self ..,?_,?_⟩,?_,?_⟩⟩
  · simp [pool,large,hb]
  · simp [owner,large]
  · exact fun _ _ y hy he => False.elim (ha ⟨y,hy,he⟩)
  intro r b R ht v h
  obtain rfl := Sum.inr.inj h
  change dist x x + 2*r ≤ R
  simpa using ht.tall

theorem isolated_fit (hx : x ∈ held d A B F) (ht : TestSite d A B x) (k : ℕ) :
    Fit d k A B F (.inl x) (.inl x) := by
  obtain ⟨h₁,h₂⟩ := mem_filter.mp hx
  have hf := h₂.resolve_left (not_not.mpr ht)
  have he := (leader_spec h₁).lone ht
  refine ⟨⟨{small x,flag x},mem_insert_of_mem (mem_insert_self ..),?_,?_⟩,?_,by simp⟩
  · simp [pool,insert_subset_iff,small,flag,h₁,hf]
  · simp [owner,small,flag,he]
  intro r b R s hb hs y hy hv
  have hy' := (small_child hy hv).1
  have he' := (mem_filter.mp ht.1).2 y (mem_filter.mp hy).1 hy'
  subst y
  rw [oldRadius,ite_eq_left ht]
  change dist x (s x) + b ≤ R
  rw [dist_symm]
  have := hs.single x
  have := hb.fail
  omega

end QXY.Cluster
