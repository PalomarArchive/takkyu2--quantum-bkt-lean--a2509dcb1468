module

public import QXY.Geometry
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Integer lifts and the periodic max distance. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Ray

abbrev Plane := ℤ × ℤ

def sep (x y : Plane) : ℕ := max (x.1-y.1).natAbs (x.2-y.2).natAbs

theorem sep_symm (x y : Plane) : sep x y = sep y x := by unfold sep; omega
theorem sep_self (x : Plane) : sep x x = 0 := by unfold sep; omega
theorem sep_add (x y z : Plane) : sep (x+z) (y+z) = sep x y := by
  simp only [sep, Prod.fst_add,Prod.snd_add,add_sub_add_right_eq_sub]
theorem sep_tri (x y z : Plane) : sep x z ≤ sep x y + sep y z := by
  apply max_le
  · rw [← sub_add_sub_cancel x.1 y.1 z.1]
    exact (Int.natAbs_add_le ..).trans (Nat.add_le_add (le_max_left ..) (le_max_left ..))
  rw [← sub_add_sub_cancel x.2 y.2 z.2]
  exact (Int.natAbs_add_le ..).trans (Nat.add_le_add (le_max_right ..) (le_max_right ..))

theorem sep_zero {x y : Plane} (h : sep x y = 0) : x = y := by
  unfold sep at h
  ext <;> omega

def project (n : ℕ) : Plane →+ Site n where
  toFun x := ((x.1:Coord n),(x.2:Coord n))
  map_zero' := by ext <;> simp
  map_add' _ _ := by ext <;> simp

variable {n : ℕ}

def pick (x : Site n) : Plane := (x.1.val, x.2.val)

@[simp] theorem project_pick (x : Site n) : project n (pick x) = x := by
  ext <;> simp [project,pick]

theorem wrap_size {x y : Plane} (h : project n x = project n y) (hne : x ≠ y) :
    side n ≤ sep x y := by
  have e : project n (x-y) = 0 := by rw [map_sub,h,sub_self]
  have h₁ : (side n) ∣ (x.1-y.1).natAbs := by
    have g : (↑(x.1-y.1) : Coord n) = 0 := congrArg Prod.fst e
    exact Int.natAbs_dvd_natAbs.mpr ((ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp g)
  have h₂ : (side n) ∣ (x.2-y.2).natAbs := by
    have g : (↑(x.2-y.2) : Coord n) = 0 := congrArg Prod.snd e
    exact Int.natAbs_dvd_natAbs.mpr ((ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp g)
  have hpos : 0 < sep x y := Nat.pos_of_ne_zero (hne ∘ sep_zero)
  apply Nat.le_of_dvd hpos
  unfold sep
  rcases max_choice (x.1-y.1).natAbs (x.2-y.2).natAbs with h|h
  · rw [h]; exact h₁
  rw [h]; exact h₂

theorem lifts (x y : Site n) :
    ∃ r, ∃ u v, project n u = x ∧ project n v = y ∧ sep u v = r :=
  ⟨_,pick x,pick y,project_pick _,project_pick _,rfl⟩

def dist (x y : Site n) : ℕ := Nat.find (lifts x y)

theorem dist_le {u v : Plane} {x y : Site n} (hu : project n u = x) (hv : project n v = y) :
    dist x y ≤ sep u v :=
  Nat.find_min' (lifts x y) ⟨u,v,hu,hv,rfl⟩

theorem dist_lift (u : Plane) (y : Site n) :
    ∃ v, project n v = y ∧ sep u v = dist (project n u) y := by
  obtain ⟨a,b,ha,hb,hs⟩ := Nat.find_spec (lifts (project n u) y)
  refine ⟨b+(u-a),by rw [map_add,map_sub,ha,hb,sub_self,add_zero],?_⟩
  have h := sep_add a b (u-a)
  rw [add_sub_cancel] at h
  exact h.trans hs

theorem dist_symm (x y : Site n) : dist x y = dist y x := by
  suffices ∀ a b : Site n, dist a b ≤ dist b a from le_antisymm (this x y) (this y x)
  intro a b
  obtain ⟨u,v,hu,hv,h⟩ := Nat.find_spec (lifts b a)
  exact (dist_le hv hu).trans_eq ((sep_symm ..).trans h)

@[simp] theorem dist_self (x : Site n) : dist x x = 0 :=
  Nat.eq_zero_of_le_zero ((dist_le (project_pick x) (project_pick x)).trans_eq (sep_self _))

theorem dist_tri (x y z : Site n) : dist x z ≤ dist x y + dist y z := by
  obtain ⟨u,v,hu,hv,h⟩ := Nat.find_spec (lifts x y)
  obtain ⟨a,ha,e⟩ := dist_lift v z
  rw [hv] at e
  exact (dist_le hu ha).trans ((sep_tri u v a).trans_eq (congrArg₂ (· + ·) h e))

def disk (x : Site n) (r : ℕ) := univ.filter (fun y => dist x y ≤ r)

@[simp] theorem mem_disk {x y : Site n} {r : ℕ} : y ∈ disk x r ↔ dist x y ≤ r := by
  simp [disk]

theorem disk_card (x : Site n) (r : ℕ) : (disk x r).card ≤ (2*r+1)^2 := by
  let a := Icc (-(r:ℤ)) (r:ℤ)
  have h : disk x r ⊆ (a ×ˢ a).image (fun v => project n v + x) := by
    intro y hy
    obtain ⟨v,hv,he⟩ := dist_lift (pick x) y
    rw [project_pick] at he
    have hs := he.le.trans (mem_disk.mp hy)
    refine mem_image.mpr ⟨v-pick x, mem_product.mpr ⟨?_,?_⟩,by rw [map_sub,project_pick,hv,sub_add_cancel]⟩
      <;> unfold sep at hs <;> rw [mem_Icc] <;> simp only [Prod.fst_sub,Prod.snd_sub] <;> omega
  refine ((card_le_card h).trans card_image_le).trans_eq ?_
  rw [card_product,← sq]
  congr 1
  rw [Int.card_Icc]
  omega

end QXY.Ray
