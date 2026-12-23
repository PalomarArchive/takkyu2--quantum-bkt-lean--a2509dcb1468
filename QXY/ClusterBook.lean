module

public import QXY.ShiftedPair
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Possible witnesses for an ordinary or oversized cluster at a specified site. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Cluster

open QXY.Ray QXY.Rough

open QXY.Rings

variable {n d r k h D m : ℕ} {x y z : Site n} {A B F : Finset (Site n)}
variable {u v : Plane} {s : Site n → Site n}
variable {a b : ℝ} {t : Chance}

abbrev Label (n : ℕ) := Site n ⊕ Site n
abbrev Mark (n : ℕ) := Label n ⊕ Site n

def small (x : Site n) : Mark n := .inl (.inl x)
def large (x : Site n) : Mark n := .inl (.inr x)
def flag (x : Site n) : Mark n := .inr x

def tariff (a b : ℝ) : Label n → ℝ := Sum.elim (fun _ => a) (fun _ => b)
def fares (a b : ℝ) (t : Chance) : Mark n → ℝ := Sum.elim (tariff a b) (fun _ => t.prob)

def billing (X : Finset (Mark n)) (a b : ℝ) (t : Chance) :=
  (∏ x ∈ X, fares a b t x)

theorem tariff_nn (ha : 0 ≤ a) (hb : 0 ≤ b) (i : Label n) : 0 ≤ tariff a b i :=
  Sum.rec (fun _ => ha) (fun _ => hb) i

theorem fares_nn (ha : 0 ≤ a) (hb : 0 ≤ b) (i : Mark n) : 0 ≤ fares a b t i :=
  Sum.rec (tariff_nn ha hb) (fun _ => t.lo) i

theorem billing_nn (ha : 0 ≤ a) (hb : 0 ≤ b) (X : Finset (Mark n)) :
    0 ≤ billing X a b t := prod_nonneg fun i _ => fares_nn ha hb i

def couple (k : ℕ) (z : Site n) (v : Plane) : Finset (Mark n) :=
  {small (start k z v), small (stop k z v)}

def triple (z : Site n) (e : Edge) : Finset (Mark n) :=
  {small z, small (z+project n e.1), small (z+project n e.2)}

def attached (z : Site n) (v : Plane) : Finset (Mark n) :=
  {large z, small (z+project n v)}

def couples (d k : ℕ) (z : Site n) :=
  ((forward d).filter fun v => start k z v ≠ stop k z v).image (couple k z)

def triples (d : ℕ) (z : Site n) :=
  ((leaves d).filter fun e => z ≠ z+project n e.1 ∧ z ≠ z+project n e.2 ∧
    z+project n e.1 ≠ z+project n e.2).image (triple z)

def ordinary (d k : ℕ) (z : Site n) :=
  insert ({large z} : Finset (Mark n)) (insert {small z,flag z} (couples d k z))

def extra (d : ℕ) (z : Site n) := (tile d).image (attached z) ∪ triples d z

def catalog (d k : ℕ) : Book (Mark n) (Label n) :=
  Sum.elim (ordinary d k) (extra d)

theorem record_pair (hd : dist x y ≤ d) (he : x ≠ y) (k : ℕ) :
    ∃ z v, v ∈ forward d ∧ {small x, small y} ∈ ordinary d k z ∧
      (start k z v = x ∧ stop k z v = y ∨ start k z v = y ∧ stop k z v = x) := by
  obtain ⟨z,v,hv,h⟩ := find_mid hd he k
  refine ⟨z,v,hv,mem_insert_of_mem (mem_insert_of_mem (mem_image.mpr ⟨v,?_,?_⟩)),h⟩
  · exact mem_filter.mpr ⟨hv,by rcases h with h|h <;> simp [h,he,he.symm]⟩
  rcases h with h|h <;> simp [couple,h,Finset.pair_comm]

theorem record_triple (hy : dist x y ≤ d) (hz : dist x z ≤ d)
    (h₁ : x ≠ y) (h₂ : x ≠ z) (h₃ : y ≠ z) : {small x,small y,small z} ∈ extra d x := by
  obtain ⟨u,hu,he⟩ := nearby hy
  obtain ⟨v,hv,hf⟩ := nearby hz
  have hn : u ≠ v := by intro h; rw [h,hf] at he; exact h₃ he.symm
  apply mem_union_right
  rcases ordered_pair hn with h|h
  · exact mem_image.mpr ⟨(u,v),mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hu,hv⟩,h⟩,
      by simpa [he,hf] using And.intro h₁ ⟨h₂,h₃⟩⟩,by simp [triple,he,hf]⟩
  exact mem_image.mpr ⟨(v,u),mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hv,hu⟩,h⟩,
    by simpa [he,hf] using And.intro h₂ ⟨h₁,h₃.symm⟩⟩,
    by simp [triple,he,hf,Finset.pair_comm]⟩

theorem record_attached (hy : dist x y ≤ d) : {large x,small y} ∈ extra d x := by
  obtain ⟨v,hv,he⟩ := nearby hy
  exact mem_union_left _ (mem_image.mpr ⟨v,hv,by simp [attached,he]⟩)

end QXY.Cluster
