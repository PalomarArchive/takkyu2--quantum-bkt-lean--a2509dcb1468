module

public import QXY.TileRules
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! An edge bound for the eight neighboring steps controls the full max-metric slope. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Rings

open QXY.Ray

variable {m h r n : ℕ} {x y u v : Plane} {z a b : ℝ}
variable {f g : Plane → ℝ} {L w : ℝ}

def towards (a b : ℤ) := if a < b then a+1 else if b < a then a-1 else a
def closer (x y : Plane) : Plane := (towards x.1 y.1,towards x.2 y.2)

theorem towards_bound {i j : ℤ} : (i - towards i j).natAbs ≤ 1 := by
  unfold towards
  split_ifs <;> omega

theorem towards_next {i j : ℤ} (h : (i-j).natAbs ≤ m+1) :
    (towards i j-j).natAbs ≤ m := by
  unfold towards
  split_ifs <;> omega

theorem closer_step (x y : Plane) : sep x (closer x y) ≤ 1 :=
  max_le towards_bound towards_bound

theorem closer_next (h : sep x y ≤ m+1) : sep (closer x y) y ≤ m :=
  max_le (towards_next (max_le_iff.mp h).1) (towards_next (max_le_iff.mp h).2)

theorem slope_of_local
    (hf : ∀ x y, sep x y ≤ 1 → |f x-f y| ≤ L) : Slope f L := by
  suffices h : ∀ k : ℕ, ∀ x y, sep x y ≤ k → |f x-f y| ≤ (k:ℝ)*L from
    fun x y => h _ x y le_rfl
  intro k
  induction k with
  | zero =>
    intro x y h
    simp [sep_zero (Nat.eq_zero_of_le_zero h)]
  | succ k ih =>
    intro x y h
    have ha := abs_sub_le (f x) (f (closer x y)) (f y)
    rw [Nat.cast_add_one]
    linarith only [ha,hf _ _ (closer_step x y),ih _ _ (closer_next h)]

theorem Slope.translated (h : Slope f L) (c : Plane) :
    Slope (fun x => f (c+x)) L := by
  intro x y
  simpa only [add_comm c,sep_add] using h (c+x) (c+y)

end QXY.Rings
