module

public import QXY.Roads
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! An equivariant height of unit vertical increment, flat across all previous disks. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Ray

variable {n j : ℕ}

def Grid (d : ℕ) (f : Plane → ℝ) := ∀ x, ∃ k : ℤ, f x = (k:ℝ)/d

def Lifted (n : ℕ) (p : ℤ) (f : Plane → ℝ) :=
  ∀ x u, project n u = 0 → f (x+u) = f x + p*(u.2:ℝ)/side n

def Direction (n : ℕ) (f : Plane → ℝ) := ∃ p, Lifted n p f

def runValue (r : Roads n j) (x : Plane) (z : ℤ) :=
  ∃ y t, r.trip x y t ∧ y.2 + 2*(t:ℤ) = z

theorem slope_exists (r : Roads n j) (x : Plane) :
    ∃ z, runValue r x z ∧ ∀ w, runValue r x w → z ≤ w := by
  refine Int.exists_least_of_bdd ⟨x.2 - (radius j:ℤ),?_⟩ ⟨_,x,0,r.here x,rfl⟩
  rintro z ⟨y,t,hy,rfl⟩
  have h := estimate_drop (r.bound hy)
  unfold sep at h
  omega

def slope (r : Roads n j) (x : Plane) := (slope_exists r x).choose

variable {r : Roads n j} {x y : Plane} {t : ℕ}

theorem slope_le (h : r.trip x y t) : slope r x ≤ slope r y + 2*(t:ℤ) := by
  obtain ⟨z,u,hz,he⟩ := (slope_exists r y).choose_spec.1
  refine (slope_exists r x).choose_spec.2 _ ⟨z,_,r.chain h hz,?_⟩
  change z.2 + 2*(u:ℤ) = slope r y at he
  omega

theorem slope_move_le (r : Roads n j) (x : Plane) {v : Plane} (hv : project n v = 0) :
    slope r (x+v) ≤ slope r x + v.2 := by
  obtain ⟨z,u,hz,he⟩ := (slope_exists r x).choose_spec.1
  refine (slope_exists r (x+v)).choose_spec.2 _ ⟨_,u,r.move hv hz,?_⟩
  change z.2 + 2*(u:ℤ) = slope r x at he
  rw [Prod.snd_add]
  omega

theorem slope_move (r : Roads n j) (x : Plane) {v : Plane} (hv : project n v = 0) :
    slope r (x+v) = slope r x + v.2 := by
  apply le_antisymm (slope_move_le r x hv)
  have hh := slope_move_le r (x+v) (show project n (-v) = 0 by rw [map_neg,hv,neg_zero])
  rw [add_neg_cancel_right,Prod.snd_neg] at hh
  omega

def ramp (r : Roads n j) (x : Plane) := (slope r x : ℝ) / side n

theorem ramp_flat (r : Roads n j) : Flat r (ramp r) := by
  intro x y h k
  have h₁ := slope_le h
  have h₂ := slope_le k
  rw [ramp,ramp,show slope r x = slope r y by omega]

theorem ramp_grid (r : Roads n j) : Grid (side n) (ramp r) :=
  fun x => ⟨slope r x,rfl⟩

theorem ramp_lifted (r : Roads n j) : Lifted n 1 (ramp r) := by
  intro x u hu
  rw [ramp,ramp,slope_move r x hu,Int.cast_add,add_div,Int.cast_one,one_mul]

theorem ramp_step (r : Roads n j) (x y : Plane) (h : sep x y ≤ 1) :
    |ramp r x - ramp r y| ≤ (2:ℝ)/side n := by
  have h₁ := slope_le (r.direct x y)
  have h₂ := slope_le (r.direct y x)
  rw [sep_symm] at h₂
  rw [ramp,ramp,← sub_div,abs_div,abs_of_nonneg (show (0:ℝ) ≤ (side n:ℝ) by positivity)]
  exact div_le_div_of_nonneg_right
    (by exact_mod_cast (show |slope r x - slope r y| ≤ 2 by rw [abs_le]; constructor <;> omega)) (Nat.cast_nonneg _)

end QXY.Ray
