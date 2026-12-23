module

public import QXY.FirstSquare
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A sum of squares for the weighted boundary variance of the first square. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Rings

open QXY.Ray

def midpoint4 (x y z w : ℝ) := (x+y+z+w)/4

theorem little_gap (a0 a1 a2 a3 b0 b1 b2 b3 c : ℝ) :
    let t := midpoint4 a0 a1 a2 a3
    2*(a0-t)^2+(b0-t)^2+
    2*(a1-t)^2+(b1-t)^2+
    2*(a2-t)^2+(b2-t)^2+
    2*(a3-t)^2+(b3-t)^2 ≤ 7/4*(
    (a0-b0)^2+(b0-a1)^2+(b0-c)^2+
    (a1-b1)^2+(b1-a2)^2+(b1-c)^2+
    (a2-b2)^2+(b2-a3)^2+(b2-c)^2+
    (a3-b3)^2+(b3-a0)^2+(b3-c)^2) := by
  intro t
  let u := midpoint4 b0 b1 b2 b3
  let err := 6/7*(a0+a2-2*t)^2+4*(u-c)^2+40/7*(u-t)^2+
    (3*(a0+a1-2*t)-7*(b0-u))^2/21+2/21*(b0-u)^2+
    (3*(a1+a2-2*t)-7*(b1-u))^2/21+2/21*(b1-u)^2+
    (3*(a2+a3-2*t)-7*(b2-u))^2/21+2/21*(b2-u)^2+
    (3*(a3+a0-2*t)-7*(b3-u))^2/21+2/21*(b3-u)^2
  have he : 0 ≤ err := by unfold err; positivity
  have hid :
    ((a0-b0)^2+(b0-a1)^2+(b0-c)^2+
    (a1-b1)^2+(b1-a2)^2+(b1-c)^2+
    (a2-b2)^2+(b2-a3)^2+(b2-c)^2+
    (a3-b3)^2+(b3-a0)^2+(b3-c)^2) - 4/7*(
    2*(a0-t)^2+(b0-t)^2+
    2*(a1-t)^2+(b1-t)^2+
    2*(a2-t)^2+(b2-t)^2+
    2*(a3-t)^2+(b3-t)^2) = err := by
    unfold err t u midpoint4
    ring
  linarith only [he,hid]

def focus (f : Plane → ℝ) := midpoint4 (f (-1,-1)) (f (1,-1)) (f (1,1)) (f (-1,1))

theorem inner_gap (f : Plane → ℝ) :
    ∑ e ∈ radial 2, (f e.2-focus f)^2 ≤ 7/4*series (edges 1) f := by
  rw [radial_two,edges_one,series,belt,spokes]
  simp (disch:=decide) only [sum_insert,sum_singleton]
  unfold focus
  linarith only [little_gap (f (-1,-1)) (f (1,-1)) (f (1,1)) (f (-1,1)) (f (0,-1)) (f (1,0)) (f (0,1)) (f (-1,0)) (f (0,0))]

end QXY.Rings
