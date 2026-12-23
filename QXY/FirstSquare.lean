module

public import QXY.InwardEdges
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The twelve central edges and the twelve edges immediately outside them. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Rings

open QXY.Ray

def pathBool (x y : Plane) : Bool := by
  let h : Decidable (arrow x y) := by
    unfold arrow along neighbor stepTo
    infer_instance
  exact @decide (arrow x y) h

theorem pathBool_iff (x y : Plane) : pathBool x y = true ↔ arrow x y := by
  simp only [pathBool,decide_eq_true_eq]

def little (m : ℕ) := ((tile m) ×ˢ tile m).filter fun e => pathBool e.1 e.2

theorem little_eq (m : ℕ) : edges m = little m := by
  ext e
  simp [edges,little,pathBool_iff]

def spokes : Finset Edge := {((-1,-1),(0,-1)),
  ((0,-1),(1,-1)),
  ((0,-1),(0,0)),
  ((1,-1),(1,0)),
  ((1,0),(1,1)),
  ((1,0),(0,0)),
  ((1,1),(0,1)),
  ((0,1),(-1,1)),
  ((0,1),(0,0)),
  ((-1,1),(-1,0)),
  ((-1,0),(-1,-1)),
  ((-1,0),(0,0))}

def belt : Finset Edge := {((-1,-2),(-1,-1)),
  ((0,-2),(0,-1)),
  ((1,-2),(1,-1)),
  ((2,-1),(1,-1)),
  ((2,0),(1,0)),
  ((2,1),(1,1)),
  ((1,2),(1,1)),
  ((0,2),(0,1)),
  ((-1,2),(-1,1)),
  ((-2,1),(-1,1)),
  ((-2,0),(-1,0)),
  ((-2,-1),(-1,-1))}

theorem edges_one : edges 1 = spokes := by
  rw [little_eq]
  decide

theorem radial_two : radial 2 = belt := by
  rw [radial,little_eq]
  decide

end QXY.Rings
