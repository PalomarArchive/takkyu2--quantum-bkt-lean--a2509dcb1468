module

public import QXY.TileStar
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Integer supersolutions for two reflection sectors of the first correction. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Rings

open QXY.Ray

variable {m h r n : ℕ} {x y u v : Plane} {z a b : ℝ}
variable {f g : Plane → ℝ} {L w : ℝ}

def scaleAt (x : Plane) : ℕ :=
  if lev x ≤ 1 then 0 else if lev x = 2 then
    if x.1.natAbs = 2 ∧ x.2.natAbs = 2 then 91 else 77
  else 100

def link (x y : Plane) : ℤ := 20000^2 - (173:ℤ)^2 * scaleAt x * scaleAt y

def ValidAt (u : Plane → ℕ) (x : Plane) : Prop :=
  0 < u x → ∑ y ∈ star 3 x, (link x x * (u x:ℤ) - link x y * (u y:ℤ)) ≥ 0

instance (u : Plane → ℕ) (x : Plane) : Decidable (ValidAt u x) := by
  unfold ValidAt
  infer_instance

def oddGrid : ℕ → ℕ → ℕ
  | 0, 0 => 0
  | 0, 1 => 0
  | 0, 2 => 0
  | 0, 3 => 0
  | 1, 0 => 123413
  | 1, 1 => 123756
  | 1, 2 => 135356
  | 1, 3 => 157252
  | 2, 0 => 246066
  | 2, 1 => 236179
  | 2, 2 => 232809
  | 2, 3 => 243585
  | 3, 0 => 380604
  | 3, 1 => 363630
  | 3, 2 => 312378
  | 3, 3 => 278130
  | _, _ => 0

def evenGrid : ℕ → ℕ → ℕ
  | 0, 0 => 608
  | 0, 1 => 589
  | 0, 2 => 1675
  | 0, 3 => 3120
  | 1, 0 => 589
  | 1, 1 => 0
  | 1, 2 => 1564
  | 1, 3 => 3122
  | 2, 0 => 1675
  | 2, 1 => 1564
  | 2, 2 => 2418
  | 2, 3 => 3316
  | 3, 0 => 3120
  | 3, 1 => 3122
  | 3, 2 => 3316
  | 3, 3 => 3465
  | _, _ => 0

def oddX (x : Plane) := oddGrid x.1.natAbs x.2.natAbs
def oddY (x : Plane) := oddGrid x.2.natAbs x.1.natAbs
def bothEven (x : Plane) := evenGrid x.1.natAbs x.2.natAbs

theorem oddX_ready : ∀ x ∈ tile 3, ValidAt oddX x ∧ (oddX x = 0 → x.1 = 0) := by decide

theorem oddY_ready : ∀ x ∈ tile 3, ValidAt oddY x ∧ (oddY x = 0 → x.2 = 0) := by decide

theorem even_ready : ∀ x ∈ tile 3, ValidAt bothEven x ∧
    (bothEven x = 0 → x.1.natAbs = 1 ∧ x.2.natAbs = 1) := by decide

end QXY.Rings
