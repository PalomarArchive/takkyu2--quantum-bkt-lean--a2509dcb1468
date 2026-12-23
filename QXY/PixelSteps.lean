module

public import QXY.PixelExp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The two-term recurrence evaluates every sixteenth on the Gaussian grid. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Mosaic

open QXY.Ray QXY.Pulse Real

variable {a b c d k l n i j r s : ℕ} {x y z t h u v q : ℝ}

namespace Window

def grid (d : ℕ) : ℕ → Window × Window
  | 0 => (⟨unit,unit⟩,negExp d 256000)
  | k+1 =>
    let B := grid d k
    let w := negExp (2*d) 256000
    (B.1.times B.2,B.2.times w)

def width (d : ℕ) := (d:ℝ)/1000

theorem grid_pair (d k : ℕ) :
    (grid d k).1.Holds (exp (-(width d)*(k/16:ℝ)^2)) ∧
    (grid d k).2.Holds (exp (-(width d)*(2*k+1)/256)) := by
  induction k with
  | zero =>
    rw [grid]
    refine ⟨?_,?_⟩
    · simp [Holds,read_unit]
    convert negExp_holds d (show 0 < 256000 by decide) using 2
    unfold width; push_cast; ring
  | succ k ih =>
    have hh := negExp_holds (2*d) (show 0 < 256000 by decide)
    have h₁ := ih.1.times ih.2
    have h₂ := ih.2.times hh
    rw [← exp_add] at h₁ h₂
    rw [grid]
    refine ⟨?_,?_⟩
    · convert h₁ using 2
      push_cast; ring
    convert h₂ using 2
    unfold width; push_cast; ring

theorem grid_holds (d k : ℕ) :
    (grid d k).1.Holds (exp (-(width d)*(k/16:ℝ)^2)) := (grid_pair d k).1

theorem width_pos (hd : 0 < d) : 0 < width d := by unfold width; positivity

end Window

end QXY.Mosaic
