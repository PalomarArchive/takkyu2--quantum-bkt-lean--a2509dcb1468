module

public import QXY.Geometry
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring

/-! Boundary edge counting at the periodic cut locus. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY

variable {n : ℕ}

def band (n k : ℕ) : Finset (Coord n) := univ.filter (fun z => rad z ≤ k)

theorem band_card (n k : ℕ) : (band n k).card ≤ 2*k+1 := by
  let f : Fin (k+1) ⊕ Fin k → Coord n :=
    Sum.elim (fun i => (i.val : Coord n)) (fun i => ((side n - i.val - 1 : ℕ) : Coord n))
  have h : band n k ⊆ univ.image f := by
    intro z hz
    have h := (mem_filter.mp hz).2
    unfold rad at h
    by_cases ha : z.val ≤ k
    · exact mem_image.mpr ⟨.inl ⟨z.val, by omega⟩, mem_univ _, ZMod.natCast_zmod_val z⟩
    · have := z.val_lt
      refine mem_image.mpr ⟨.inr ⟨side n - z.val - 1, by omega⟩, mem_univ _, ?_⟩
      change ((side n - (side n - z.val - 1) - 1 : ℕ) : Coord n) = z
      rw [show side n - (side n - z.val - 1) - 1 = z.val by omega, ZMod.natCast_zmod_val]
  refine ((card_le_card h).trans card_image_le).trans ?_
  rw [card_univ, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
  omega

def ball (n k : ℕ) : Finset (Site n) := univ.filter (fun x => R x ≤ k)

theorem ball_card (n k : ℕ) : (ball n k).card ≤ (2*k+1)^2 := by
  have h : ball n k ⊆ band n k ×ˢ band n k := by
    intro x hx
    have hh := max_le_iff.mp (mem_filter.mp hx).2
    exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _, hh.1⟩, mem_filter.mpr ⟨mem_univ _, hh.2⟩⟩
  refine (card_le_card h).trans ?_
  rw [card_product, sq]
  exact Nat.mul_le_mul (band_card n k) (band_card n k)

def cuts (k r s : ℕ) : Prop := (r ≤ k ∧ k < s) ∨ (s ≤ k ∧ k < r)

theorem cut_swap (k r s : ℕ) : cuts k r s ↔ cuts k s r := or_comm

theorem cut_base (k t : ℕ) (z : Coord n)
    (h : cuts k (max (rad z) t) (max (rad (z+1)) t)) :
    (z.val = k ∨ z.val = side n - k - 1) ∧ t ≤ k := by
  have := z.val_lt
  unfold cuts rad at h
  rw [plus_one_val] at h
  split at h <;> omega

def rim (n k : ℕ) : Finset (Coord n) := {(k : Coord n), ((side n - k - 1 : ℕ) : Coord n)}

theorem rim_card (n k : ℕ) : (rim n k).card ≤ 2 := by
  unfold rim
  exact (card_insert_le ..).trans (by simp)

theorem rim_band (k t : ℕ) (z : Coord n)
    (h : cuts k (max (rad z) t) (max (rad (z+1)) t)) :
    z ∈ rim n k ∧ t ≤ k := by
  obtain ⟨ha,hb⟩ := cut_base k t z h
  refine ⟨?_,hb⟩
  rcases ha with ha | ha
  · exact mem_insert.mpr (Or.inl (by rw [← ha, ZMod.natCast_zmod_val]))
  · exact mem_insert.mpr (Or.inr (mem_singleton.mpr (by rw [← ha, ZMod.natCast_zmod_val])))

def boundary (n k : ℕ) : Finset (Arc n) :=
  univ.filter (fun a => cuts k (R (src a)) (R (dst a)))

def sideLabel (p : ((Coord n × Coord n) × (Bool × Bool))) : Arc n :=
  (((if p.2.1 then p.1.swap else p.1), p.2.1), p.2.2)

theorem boundary_card (n k : ℕ) : (boundary n k).card ≤ 8 * (2*k+1) := by
  let d := (rim n k ×ˢ band n k) ×ˢ (univ : Finset (Bool × Bool))
  have h : boundary n k ⊆ d.image sideLabel := by
    rintro ⟨⟨⟨x,y⟩,i⟩,b⟩ ha
    have hc : cuts k (R (x,y)) (R ((x,y) + step i)) := by
      have ht := (mem_filter.mp ha).2
      cases b
      · exact ht
      · exact (cut_swap ..).mp ht
    cases i
    · simp only [step, Bool.false_eq_true, ite_false, R, Prod.fst_add, Prod.snd_add, add_zero] at hc
      obtain ⟨h₁,h₂⟩ := rim_band k (rad y) x hc
      exact mem_image.mpr ⟨((x,y),(false,b)), mem_product.mpr
        ⟨mem_product.mpr ⟨h₁,mem_filter.mpr ⟨mem_univ _,h₂⟩⟩, mem_univ _⟩,rfl⟩
    · simp only [step, ite_true, R, Prod.fst_add, Prod.snd_add, add_zero] at hc
      rw [max_comm (rad x), max_comm (rad x)] at hc
      obtain ⟨h₁,h₂⟩ := rim_band k (rad x) y hc
      exact mem_image.mpr ⟨((y,x),(true,b)), mem_product.mpr
        ⟨mem_product.mpr ⟨h₁,mem_filter.mpr ⟨mem_univ _,h₂⟩⟩, mem_univ _⟩,rfl⟩
  refine ((card_le_card h).trans card_image_le).trans ?_
  unfold d
  rw [card_product, card_product, card_univ, Fintype.card_prod, Fintype.card_bool]
  exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul (rim_card n k) (band_card n k))).trans_eq (by ring)

end QXY
