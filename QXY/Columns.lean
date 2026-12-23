module

public import QXY.GateStep
public import QXY.Square

/-! Exact expression of the rectangular spin generator as an array of columns. -/

@[expose] public section
noncomputable section

open Classical Matrix Finset

namespace QXY

variable {X Y D : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  [Fintype D] [DecidableEq D] {m n p : ℕ}

theorem group_tensor (A : X × Y → Mat D ℂ) :
    renameMat (Equiv.curry X Y D) (tensor A) = tensor (fun x => tensor (fun y => A (x,y))) := by
  apply rename_ext
  intro σ τ
  rw [tensor,Matrix.of_apply,Fintype.prod_prod_type]
  rfl

theorem group_slot (x : X) (y : Y) (A : Mat D ℂ) :
    renameMat (Equiv.curry X Y D) (atSlot (x,y) A) = atSlot x (atSlot y A) := by
  change renameMat _ (tensor (here (x,y) A)) = tensor (here x (atSlot y A))
  rw [group_tensor]
  congr 1
  funext z
  by_cases h : z = x
  · subst z
    rw [show here x (atSlot y A) x = atSlot y A by simp [here]]
    change tensor _ = tensor (here y A)
    congr 1
    funext t
    simp [here]
  simp [here,h,tensor_one]

abbrev Column (m p : ℕ) := Spins m (Coord p)
abbrev Lane (p : ℕ) := Coord p × Bool
abbrev Mark (p : ℕ) := Option (Lane p)
abbrev Record (p k : ℕ) := Fin k → Mark p

def vNet (p : ℕ) : Net (Coord p) (Coord p) := fun y b => if b then y+1 else y
def vAngles (v : ℝ) (y : Coord p) := if lastCoord y then v else 0
def interior (m p : ℕ) (c v : ℝ) := network m c (vNet p) (tag (vAngles v))
def leftOp (m : ℕ) (a : Lane p) := siteSpin m a.1 a.2
def rightOp (m : ℕ) (a : Lane p) := siteSpin m a.1 (!a.2)
def xWeight (c u : ℝ) (x : Coord n) (a : Lane p) :=
  (c:ℂ) * spinPhase a.2 (if lastCoord x then u else 0)

def grouped (m : ℕ) (c : ℝ) (n p : ℕ) (u v : ℝ) :=
  columnGenerator (n := n) (I := Lane p) (xWeight c u) (leftOp m) (rightOp m) (interior m p c v)

def regroup (m n p : ℕ) := Equiv.curry (Coord n) (Coord p) (Digit m)

theorem group_spin (m : ℕ) (x : Coord n) (y : Coord p) (b : Bool) :
    renameMat (regroup m n p) (siteSpin m (x,y) b) = atSlot x (siteSpin m y b) :=
  group_slot _ _ _

theorem group_x (m : ℕ) (x : Coord n) (y : Coord p) (b : Bool) :
    renameMat (regroup m n p) (edgeOp m (gridNet n p) (((x,y),false),b)) =
      atSlot (x+1) (leftOp m (y,b)) * atSlot x (rightOp m (y,b)) := by
  rw [edgeOp,map_mul]
  exact congrArg₂ (· * ·) (group_spin m (x+1) y b) (group_spin m x y (!b))

theorem group_y (m : ℕ) (x : Coord n) (y : Coord p) (b : Bool) :
    renameMat (regroup m n p) (edgeOp m (gridNet n p) (((x,y),true),b)) =
      atSlot x (edgeOp m (vNet p) (y,b)) := by
  rw [edgeOp,edgeOp,map_mul,map_mul]
  exact congrArg₂ (· * ·) (group_spin m x (y+1) b) (group_spin m x y (!b))

theorem grouped_eq (m : ℕ) (c : ℝ) (n p : ℕ) (u v : ℝ) :
    renameMat (regroup m n p) (network m c (gridNet n p) (tag (angles u v))) =
      grouped m c n p u v := by
  simp only [grouped,columnGenerator,interior,network,install,Fintype.sum_prod_type,map_smul,
    map_sum,Finset.smul_sum,← sum_add_distrib]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun b _ => ?_
  rw [Fintype.sum_bool, add_comm, group_x, group_y]
  simp [xWeight,tag,angles,vAngles,seamX,seamY,smul_smul]

end QXY
