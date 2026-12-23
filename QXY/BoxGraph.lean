module

public import QXY.RampRatio
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Orient each grid edge inward, or counterclockwise on a perimeter. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Rings

open QXY.Ray

variable {m h r n : ℕ} {x y u v : Plane} {z a b : ℝ}

def lev (x : Plane) := sep x 0

theorem lev_eq (x : Plane) : lev x = max x.1.natAbs x.2.natAbs := by simp [lev,sep]

def stepTo (x y : Plane) : Prop :=
  (y.1=x.1+1 ∧ y.2=x.2) ∨ (y.2=x.2+1 ∧ y.1=x.1)
def neighbor (x y : Plane) : Prop := stepTo x y ∨ stepTo y x

def along (x y : Plane) : Prop :=
  (x.2 < 0 ∧ y.1=x.1+1 ∧ y.2=x.2) ∨
  (x.1 > 0 ∧ y.2=x.2+1 ∧ y.1=x.1) ∨
  (x.2 > 0 ∧ y.1=x.1-1 ∧ y.2=x.2) ∨
  (x.1 < 0 ∧ y.2=x.2-1 ∧ y.1=x.1)

def arrow (x y : Plane) : Prop :=
  neighbor x y ∧ (lev y < lev x ∨ lev y = lev x ∧ along x y)

theorem neighbor.step (h : neighbor x y) : sep x y ≤ 1 := by
  unfold neighbor stepTo at h
  unfold sep
  omega

theorem neighbor.symm (h : neighbor x y) : neighbor y x := Or.symm h

theorem neighbor.range (h : neighbor x y) : lev y ≤ lev x + 1 := by
  unfold lev
  have := sep_tri y x 0
  have := h.symm.step
  omega

theorem arrow.lower (h : arrow x y) : lev y ≤ lev x :=
  h.2.elim le_of_lt fun h => h.1.le

theorem arrow.opposite (h : arrow x y) : ¬arrow y x := by
  intro hh
  have he := h.lower.antisymm hh.lower
  have hx := (h.2.resolve_left (by omega)).2
  have hy := (hh.2.resolve_left (by omega)).2
  unfold along at hx hy
  omega

theorem rim_cases (h : lev x = m) :
    -(m:ℤ) ≤ x.1 ∧ x.1 ≤ m ∧ -(m:ℤ) ≤ x.2 ∧ x.2 ≤ m ∧
    (x.1 = m ∨ x.1 = -(m:ℤ) ∨ x.2 = m ∨ x.2 = -(m:ℤ)) := by
  rw [lev_eq] at h
  omega

theorem core_cases (h : lev x < m) :
    -(m:ℤ) < x.1 ∧ x.1 < m ∧ -(m:ℤ) < x.2 ∧ x.2 < m := by
  rw [lev_eq] at h
  omega

theorem neighbor.orient (h : neighbor x y) : arrow x y ∨ arrow y x := by
  rcases lt_trichotomy (lev x) (lev y) with hn|hn|hn
  · exact .inr ⟨h.symm,.inl hn⟩
  · have he : along x y ∨ along y x := by
      unfold neighbor stepTo at h
      unfold along
      rw [lev_eq,lev_eq] at hn
      rcases h with (⟨h,r⟩|⟨h,r⟩)|(⟨h,r⟩|⟨h,r⟩)
      · by_cases hz : x.2 = 0
        · simp [r,hz] at hn; omega
        · clear hn; omega
      · by_cases hz : x.1 = 0
        · simp [r,hz] at hn; omega
        · clear hn; omega
      · by_cases hz : y.2 = 0
        · simp [r,hz] at hn; omega
        · clear hn; omega
      by_cases hz : y.1 = 0
      · simp [r,hz] at hn; omega
      · clear hn; omega
    exact he.imp (fun he => ⟨h,.inr ⟨hn.symm,he⟩⟩) (fun he => ⟨h.symm,.inr ⟨hn,he⟩⟩)
  exact .inl ⟨h,.inl hn⟩

theorem radial_unique (h : neighbor x y) (h' : neighbor x v) (hy : lev y < lev x)
    (hv : lev v < lev x) : y = v := by
  have ha := (rim_cases (x:=x) rfl).2.2.2.2
  have hb := core_cases hy
  have hc := core_cases hv
  clear hy hv
  unfold neighbor stepTo at h h'
  apply Prod.ext <;> omega

theorem along_unique (h : along x y) (h' : along x v) (hy : lev y = lev x)
    (hv : lev v = lev x) : y = v := by
  have ha := rim_cases (x:=x) rfl
  have hb := rim_cases hy
  have hc := rim_cases hv
  clear hy hv
  unfold along at h h'
  apply Prod.ext <;> omega

end QXY.Rings
