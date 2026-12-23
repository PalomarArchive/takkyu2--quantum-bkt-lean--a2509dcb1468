module

public import QXY.BoxGraph
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Finite energy of all edges in a centered square. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Rings

open QXY.Ray

variable {m h r n : ℕ} {x y u v : Plane} {z a b : ℝ}

abbrev Edge := Plane × Plane
def tile (m : ℕ) : Finset Plane :=
  (Icc (-(m:ℤ)) (m:ℤ)) ×ˢ (Icc (-(m:ℤ)) (m:ℤ))

def edges (m : ℕ) : Finset Edge :=
  ((tile m) ×ˢ (tile m)).filter (fun e => arrow e.1 e.2)

def radial (m : ℕ) :=
  (edges m).filter fun e => lev e.1 = m ∧ lev e.2 < m
def rim (m : ℕ) :=
  (edges m).filter fun e => lev e.1 = m ∧ lev e.2 = m

variable {e : Edge}

theorem in_tile : x ∈ tile m ↔ lev x ≤ m := by
  simp only [tile,mem_product,mem_Icc,lev_eq]
  omega

theorem in_edges : e ∈ edges m ↔ arrow e.1 e.2 ∧ lev e.1 ≤ m := by
  simp only [edges,mem_filter,mem_product,in_tile]
  exact ⟨fun h => ⟨h.2,h.1.1⟩,fun h => ⟨⟨h.2,h.1.lower.trans h.2⟩,h.1⟩⟩

theorem in_radial : e ∈ radial m ↔ neighbor e.1 e.2 ∧ lev e.1 = m ∧ lev e.2 < m := by
  rw [radial,mem_filter,in_edges]
  exact ⟨fun h => ⟨h.1.1.1,h.2⟩,fun h =>
    ⟨⟨⟨h.1,.inl (h.2.2.trans_eq h.2.1.symm)⟩,h.2.1.le⟩,h.2⟩⟩

theorem in_rim : e ∈ rim m ↔ along e.1 e.2 ∧ lev e.1 = m ∧ lev e.2 = m := by
  rw [rim,mem_filter,in_edges]
  constructor
  · rintro ⟨⟨⟨_,ha⟩,_⟩,h,g⟩
    exact ⟨(ha.resolve_left (by omega)).2,h,g⟩
  rintro ⟨ha,h,g⟩
  refine ⟨⟨⟨?_,.inr ⟨g.trans h.symm,ha⟩⟩,h.le⟩,h,g⟩
  unfold along at ha
  unfold neighbor stepTo
  omega

theorem radial_inj : Set.InjOn (fun e : Edge => e.1) (radial m) := by
  intro e he d hd hh
  obtain ⟨h₁,h₂,h₃⟩ := in_radial.mp he
  obtain ⟨h₄,h₅,h₆⟩ := in_radial.mp hd
  change e.1=d.1 at hh
  rw [← hh] at h₄
  exact Prod.ext hh (radial_unique h₁ h₄ (h₃.trans_eq h₂.symm) (h₆.trans_eq h₂.symm))

def series (E : Finset Edge) (f : Plane → ℝ) := ∑ e ∈ E, (f e.1-f e.2)^2

theorem split_square {f : Plane → ℝ} (hm : 0 < m) :
    series (edges m) f =
      series (edges (m-1)) f + series (radial m) f + series (rim m) f := by
  have he : edges m = (edges (m-1) ∪ radial m) ∪ rim m := by
    ext e
    simp only [mem_union,radial,rim,mem_filter,in_edges]
    have : arrow e.1 e.2 → lev e.2 ≤ lev e.1 := arrow.lower
    grind
  have hd : Disjoint (edges (m-1)) (radial m) := by
    rw [disjoint_left]
    intro e he ht
    have := (in_edges.mp he).2
    have := (in_radial.mp ht).2
    omega
  have hh : Disjoint (edges (m-1) ∪ radial m) (rim m) := by
    rw [disjoint_left]
    intro e he ht
    have := (in_rim.mp ht).2
    rcases mem_union.mp he with he|he
    · have := (in_edges.mp he).2; omega
    have := (in_radial.mp he).2
    omega
  rw [he,series,sum_union hh,sum_union hd]
  rfl

end QXY.Rings
