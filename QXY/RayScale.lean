module

public import QXY.Plane
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Scales for disjoint clearance and the radii of the dependence neighborhoods. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Ray

def radius (j : ℕ) : ℕ := 2^(12+12*j)
def reach (j : ℕ) : ℕ := 2^(10+13*j)
def horizon (j : ℕ) : ℕ := 2^(22+13*j)
def lag (j : ℕ) : ℕ := 3*j/4
def huge (n j : ℕ) : Prop := 2*horizon j < side n

theorem radius_pos (j : ℕ) : 0 < radius j := by unfold radius; positivity
theorem radius_succ (j : ℕ) : radius (j+1) = 4096*radius j := by
  unfold radius
  rw [show 12+12*(j+1) = 12+(12+12*j) by omega,pow_add]
  rfl

theorem reach_succ (j : ℕ) : reach (j+1) = 2*horizon j := by
  unfold reach horizon
  rw [show 10+13*(j+1) = 1+(22+13*j) by omega,pow_add,pow_one]

theorem reach_mono : Monotone reach := by
  intro i j hij
  exact Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 10+13*i ≤ 10+13*j)

theorem horizon_scale (j : ℕ) : horizon j = 1024 * (2^j * radius j) := by
  unfold radius horizon
  rw [show 22+13*j = 10+(j+(12+12*j)) by omega,pow_add,pow_add 2 j]
  rfl

theorem huge_mono {n j k : ℕ} (h : huge n k) (hj : j ≤ k) : huge n j := by
  unfold huge at *
  rw [← reach_succ] at *
  exact lt_of_le_of_lt (reach_mono (Nat.succ_le_succ hj)) h

theorem margin (j : ℕ) : 1024 * radius j ≤ horizon j := by
  rw [horizon_scale]
  exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (by positivity))

theorem lag_le (j : ℕ) : lag j ≤ j := by unfold lag; omega
theorem lag_separate (j : ℕ) : 2 * reach (lag j) ≤ radius j := by
  unfold radius reach lag
  rw [← pow_succ']
  exact Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)

theorem reach_plus (j : ℕ) : reach j + horizon j ≤ reach (j+1) := by
  have h : reach j ≤ horizon j :=
    Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 10+13*j ≤ 22+13*j)
  rw [reach_succ]
  omega

variable {n j : ℕ}

def Spread (j : ℕ) (A : Finset (Site n)) :=
  ∀ x ∈ A, ∀ y ∈ A, x ≠ y → horizon j < 2 * dist x y

def over (A : Finset (Site n)) (x : Plane) : Prop := project n x ∈ A

theorem spread_lift {A : Finset (Site n)} (hh : huge n j) (h : Spread j A)
    {x y : Plane} (hx : over A x) (hy : over A y) (hne : x ≠ y) :
    horizon j < 2 * sep x y := by
  by_cases he : project n x = project n y
  · have := wrap_size he hne
    unfold huge at hh
    omega
  have := h _ hx _ hy he
  have := dist_le (show project n x = _ from rfl) (show project n y = _ from rfl)
  omega

end QXY.Ray
