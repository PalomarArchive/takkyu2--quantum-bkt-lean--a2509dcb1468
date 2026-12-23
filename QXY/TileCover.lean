module

public import QXY.LocalRepair
public import QXY.Gather
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Disjoint local charts in the periodic lattice. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Rings

open QXY.Ray

open QXY.Rough
variable {m h r n : ℕ} {x y u v : Plane} {z a b : ℝ}
variable {f g : Plane → ℝ} {L w : ℝ}
variable {p : ℤ} {A : Finset (Site n)} {c d : Site n} {e : Edge} {q : Bond n}

structure Spaced (A : Finset (Site n)) (h : ℕ) : Prop where
  span : 2*h < side n
  apart : Apart (2*h) A

def Located (A : Finset (Site n)) (h : ℕ) (s : Site n) (c : Site n) (x : Plane) :=
  c ∈ A ∧ lev x ≤ h ∧ project n (pick c + x) = s

def footprint (A : Finset (Site n)) (h : ℕ) (s : Site n) :=
  ∃ k : Site n × Plane, Located A h s k.1 k.2

def outside (A : Finset (Site n)) (h : ℕ) (s : Site n) :=
  ∀ c ∈ A, h ≤ dist c s

theorem lev_sep (x y : Plane) : lev (x-y) = sep x y := by simp [lev,sep]

theorem lev_sub (x y : Plane) : lev (x-y) ≤ lev x + lev y := by
  rw [lev_sep]
  unfold lev
  have hh := sep_tri x 0 y
  rwa [sep_symm 0 y] at hh

theorem proj_offset (c : Site n) (x : Plane) :
    project n (pick c+x) = c+project n x := by rw [map_add,project_pick]

variable {s : Site n}

theorem Located.price (hu : Located A h s c x) : dist c s ≤ h := by
  refine (dist_le (project_pick _) hu.2.2).trans ?_
  rw [← lev_sep,show pick c - (pick c+x) = -x by simp]
  simpa [lev,sep] using hu.2.1

theorem Spaced.one (ha : Spaced A h) (hu : Located A h s c x) (hv : Located A h s d y) :
    c = d ∧ x = y := by
  have he : c = d := by
    by_contra hn
    have := ha.apart _ hu.1 _ hv.1 hn
    have hl := dist_tri c s d
    rw [dist_symm s d] at hl
    have := hu.price
    have := hv.price
    omega
  subst d
  refine ⟨rfl,?_⟩
  by_contra hn
  have hp : project n x = project n y := by
    have hd := hu.2.2.trans hv.2.2.symm
    rwa [proj_offset,proj_offset,add_right_inj] at hd
  have hm := wrap_size hp hn
  rw [← lev_sep] at hm
  have ht := lev_sub x y
  have := ha.span
  have := hu.2.1
  have := hv.2.1
  omega

theorem outside.chart (hs : outside A h s) (hh : Located A h s c x) :
    h ≤ lev x := by
  refine (hs _ hh.1).trans ((dist_le (project_pick _) hh.2.2).trans ?_)
  simp [lev,sep]

theorem located_from {i : ℕ} (hc : c ∈ A) (hs : dist c s ≤ i) :
    ∃ x, Located A i s c x := by
  obtain ⟨v,hv,he⟩ := dist_lift (pick c) s
  refine ⟨v-pick c,hc,?_,by rwa [add_sub_cancel]⟩
  rw [lev_sep,sep_symm,he,project_pick]
  exact hs

end QXY.Rings
