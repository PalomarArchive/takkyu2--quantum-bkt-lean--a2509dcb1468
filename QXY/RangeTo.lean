module

public import QXY.Quiet
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The least path length to a specified translate, with the cost of each earlier plateau set to zero. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Rough

open QXY.Ray

variable {n : ℕ} {i : Scale} {r : Metric n i} {x y : Plane} {t : ℕ}

theorem rangeTo_exists (r : Metric n i) (c : Site n) (x : Plane) :
    ∃ t, ∃ y, project n y = c ∧ r.trip x y t :=
  ⟨_,pick c,project_pick _,r.direct ..⟩

def rangeTo (r : Metric n i) (c : Site n) (x : Plane) := Nat.find (rangeTo_exists r c x)

theorem rangeTo_le (h : r.trip x y t) (c : Site n) : rangeTo r c x ≤ t + rangeTo r c y := by
  obtain ⟨z,hz,ht⟩ := Nat.find_spec (rangeTo_exists r c y)
  exact Nat.find_min' (rangeTo_exists r c x) ⟨_,hz,r.chain h ht⟩

theorem rangeTo_move_le (r : Metric n i) (c : Site n) (x : Plane) {v : Plane}
    (hv : project n v = 0) : rangeTo r c (x+v) ≤ rangeTo r c x := by
  obtain ⟨z,hz,ht⟩ := Nat.find_spec (rangeTo_exists r c x)
  exact Nat.find_min' (rangeTo_exists r c (x+v))
    ⟨_,by rw [map_add,hz,hv,add_zero],r.move hv ht⟩

theorem rangeTo_move (r : Metric n i) (c : Site n) (x : Plane) {v : Plane}
    (hv : project n v = 0) : rangeTo r c (x+v) = rangeTo r c x := by
  apply le_antisymm (rangeTo_move_le r c x hv)
  have hh := rangeTo_move_le r c (x+v) (show project n (-v) = 0 by rw [map_neg,hv,neg_zero])
  rwa [add_neg_cancel_right] at hh

theorem rangeTo_bound (r : Metric n i) (c : Site n) (x : Plane) :
    (dist c (project n x):ℝ) ≤ i.D * rangeTo r c x + i.B := by
  obtain ⟨y,hy,h⟩ := Nat.find_spec (rangeTo_exists r c x)
  refine le_trans ?_ (r.bound h)
  exact_mod_cast (dist_le hy (show project n x = _ from rfl)).trans_eq (sep_symm y x)

theorem rangeTo_short (r : Metric n i) (c : Site n) (x : Plane) :
    rangeTo r c x ≤ dist c (project n x) := by
  obtain ⟨y,hy,h⟩ := dist_lift x c
  rw [dist_symm,← h]
  exact Nat.find_min' (rangeTo_exists r c x) ⟨y,hy,r.direct ..⟩

theorem rangeTo_close (r : Metric n i) (c : Site n) (h : sep x y ≤ 1) :
    rangeTo r c x ≤ rangeTo r c y+1 ∧ rangeTo r c y ≤ rangeTo r c x+1 := by
  have h₁ := rangeTo_le (r.direct x y) c
  have h₂ := rangeTo_le (r.direct y x) c
  rw [sep_symm] at h₂
  omega

theorem rangeTo_level (r : Metric n i) (c : Site n) (g : ℕ → ℝ) :
    Level r (fun x => g (rangeTo r c x)) := by
  intro x y h k
  have h₁ := rangeTo_le h c
  have h₂ := rangeTo_le k c
  dsimp
  rw [show rangeTo r c x = rangeTo r c y by omega]

end QXY.Rough
