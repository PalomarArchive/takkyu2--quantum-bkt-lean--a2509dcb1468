module

public import QXY.Capped
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Counting the two exits of each coordinate line through a torus square. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Rough

open QXY.Ray

variable {n t : ℕ} {c : Site n}

def dir (u : Bool) : Plane := if u then unitH else unitV
def face (u : Bool) (j i : ℤ) : Plane := if u then (j,i) else (i,j)
def fringe (u : Bool) (c : Site n) (j : ℤ) (t : ℕ) : Finset (Site n) :=
  (Icc (-(t:ℤ)) t).image fun i => project n (face u j i) + c

theorem fringe_size (u : Bool) (c : Site n) (j : ℤ) (t : ℕ) :
    (fringe u c j t).card ≤ 2*t+1 := by
  refine card_image_le.trans_eq ?_
  rw [Int.card_Icc]
  omega

theorem far_lift (u : Bool) {x v : Plane} (hv : project n v = c)
    (ht : sep x v = t) (h : t < dist c (project n (x-dir u))) :
    project n x ∈ fringe u c (-(t:ℤ)) t := by
  have hl := h.trans_le (dist_le hv rfl)
  obtain ⟨l,he,h₁,h₂⟩ : ∃ l, face u (-(t:ℤ)) l = x-v ∧ -(t:ℤ) ≤ l ∧ l ≤ t := by
    cases u
    · refine ⟨x.1-v.1,?_,?_,?_⟩ <;> simp [Prod.ext_iff,sep,dir,unitV,face] at * <;> omega
    refine ⟨x.2-v.2,?_,?_,?_⟩ <;> simp [Prod.ext_iff,sep,dir,unitH,face] at * <;> omega
  exact mem_image.mpr ⟨l,mem_Icc.mpr ⟨h₁,h₂⟩,by rw [he,map_sub,hv,sub_add_cancel]⟩

theorem near_lift (u : Bool) {x v : Plane} (hv : project n v = c)
    (ht : sep (x-dir u) v = t) (h : t < dist c (project n x)) :
    project n x ∈ fringe u c ((t:ℤ)+1) t := by
  have hl := h.trans_le (dist_le hv rfl)
  obtain ⟨l,he,h₁,h₂⟩ : ∃ l, face u ((t:ℤ)+1) l = x-v ∧ -(t:ℤ) ≤ l ∧ l ≤ t := by
    cases u
    · refine ⟨x.1-v.1,?_,?_,?_⟩ <;> simp [Prod.ext_iff,sep,dir,unitV,face] at * <;> omega
    refine ⟨x.2-v.2,?_,?_,?_⟩ <;> simp [Prod.ext_iff,sep,dir,unitH,face] at * <;> omega
  exact mem_image.mpr ⟨l,mem_Icc.mpr ⟨h₁,h₂⟩,by rw [he,map_sub,hv,sub_add_cancel]⟩

def sides (u : Bool) (c : Site n) (W : ℕ) :=
  (range W).biUnion fun j =>
    fringe u c (-((j+1:ℕ):ℤ)) (j+1) ∪ fringe u c (((j+1:ℕ):ℤ)+1) (j+1)

theorem sides_card (u : Bool) (c : Site n) (W : ℕ) :
    (sides u c W).card ≤ 2*W^2 + 4*W := by
  have he : ∑ j ∈ range W, ((2*(j+1)+1)+(2*(j+1)+1)) = 2*W^2 + 4*W := by
    induction W with
    | zero => simp
    | succ W ih => rw [sum_range_succ,ih]; ring
  refine card_biUnion_le.trans ((sum_le_sum ?_).trans_eq he)
  intro j _
  exact (card_union_le ..).trans (Nat.add_le_add (fringe_size ..) (fringe_size ..))

end QXY.Rough
