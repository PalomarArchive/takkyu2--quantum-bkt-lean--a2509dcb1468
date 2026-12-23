module

public import QXY.PhaseGauge
public import QXY.Fourier
import Mathlib.Tactic.Positivity

/-! Rectangular quantum tori, with two independent seam angles. -/

@[expose] public section
noncomputable section

open Classical Matrix Finset NormedSpace

namespace QXY

abbrev Rect (n p : ℕ) := Coord n × Coord p
abbrev Edge (n p : ℕ) := Rect n p × Bool

variable {m n p : ℕ} {c J β : ℝ}

def rectTip (e : Edge n p) : Rect n p :=
  if e.2 then (e.1.1,e.1.2+1) else (e.1.1+1,e.1.2)

def gridNet (n p : ℕ) : Net (Edge n p) (Rect n p) :=
  fun e b => if b then rectTip e else e.1

def lastCoord (z : Coord n) := decide (z.val + 1 = side n)
def seamX (e : Edge n p) := !e.2 && lastCoord e.1.1
def seamY (e : Edge n p) := e.2 && lastCoord e.1.2

def angles (u v : ℝ) (e : Edge n p) := (if seamX e then u else 0) + (if seamY e then v else 0)

def boxZ (m : ℕ) (c : ℝ) (n p : ℕ) (u v : ℝ) := netZ m c (gridNet n p) (tag (angles u v))

def freeZ (m : ℕ) (c : ℝ) (n p : ℕ) := boxZ m c n p 0 0
def dropX (m : ℕ) (c : ℝ) (n p : ℕ) := 1 - boxZ m c n p (Real.pi/2) 0 / freeZ m c n p
def dropY (m : ℕ) (c : ℝ) (n p : ℕ) := 1 - boxZ m c n p 0 (Real.pi/2) / freeZ m c n p

theorem grid_noloop (n p : ℕ) : NoLoop (gridNet n p) := by
  rintro ⟨⟨x,y⟩,b⟩
  cases b <;> simp [gridNet,rectTip,one_ne_zero_coord]

theorem boxZ_pos (m : ℕ) (c : ℝ) (n p : ℕ) (u v : ℝ) : 0 < boxZ m c n p u v :=
  netZ_pos m c (grid_noloop n p) (tag_paired _)

theorem freeZ_pos (m : ℕ) (c : ℝ) (n p : ℕ) : 0 < freeZ m c n p := boxZ_pos ..

theorem freeZ_eq (m : ℕ) (c : ℝ) (n p : ℕ) :
    freeZ m c n p = netZ m c (gridNet n p) (neutral _) := by
  rw [freeZ,boxZ,show angles (n := n) (p := p) 0 0 = fun _ => 0 by funext; simp [angles],
    tag_zero]

theorem boxZ_le (hc : 0 ≤ c) (m n p : ℕ) (u v : ℝ) :
    boxZ m c n p u v ≤ freeZ m c n p := by
  rw [freeZ_eq]
  exact netZ_upper hc m _ (tag_norm _)

theorem dropX_range (hc : 0 ≤ c) (m n p : ℕ) : 0 ≤ dropX m c n p ∧ dropX m c n p < 1 :=
  ⟨sub_nonneg.mpr ((div_le_one (freeZ_pos ..)).mpr (boxZ_le hc ..)),
    sub_lt_self _ (div_pos (boxZ_pos ..) (freeZ_pos ..))⟩

def swapEdge (n p : ℕ) : Edge n p ≃ Edge p n :=
  (Equiv.prodComm _ _).prodCongr ⟨Bool.not,Bool.not,Bool.not_not,Bool.not_not⟩

theorem boxZ_swap (m : ℕ) (c : ℝ) (n p : ℕ) (u v : ℝ) :
    boxZ m c n p u v = boxZ m c p n v u := by
  apply netZ_rename m c (Equiv.prodComm _ _) (swapEdge n p)
  · rintro ⟨⟨x,y⟩,b⟩ r
    cases b <;> cases r <;> rfl
  rintro ⟨⟨x,y⟩,b⟩ r
  cases b <;> simp [tag,angles,seamX,seamY,swapEdge]

theorem freeZ_swap (m : ℕ) (c : ℝ) (n p : ℕ) :
    freeZ m c n p = freeZ m c p n := boxZ_swap m c n p 0 0

theorem dropY_swap (m : ℕ) (c : ℝ) (n p : ℕ) :
    dropY m c n p = dropX m c p n := by rw [dropX,dropY,boxZ_swap,freeZ_swap]

theorem quarter_grid (n p : ℕ) :
    quarterTags (seamX (n := n) (p := p)) = tag (angles (Real.pi/2) 0) := by
  funext ⟨e,b⟩
  cases h : seamX e <;> simp [quarterTags,h,tag,angles,spinPhase_quarter]

end QXY
