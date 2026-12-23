module

public import QXY.FilmList
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Integer windows for weighted sums at grid points. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Mosaic

open QXY.Ray QXY.Pulse Real

variable {a b c d k l n i j r s : ℕ} {x y z t h u v q : ℝ}
variable {A B : List Dot} {o : Dot} {f g : Dot → ℝ}

namespace Window
variable {B C : Window}
def plus (B C : Window) : Window := ⟨B.lo+C.lo,B.hi+C.hi⟩
def ratio (a b : ℕ) : Window := ⟨a*unit/b,a*unit/b+1⟩
def exactNum (k : ℕ) : Window := ⟨k,k⟩

theorem ratio_holds (a : ℕ) (hb : 0 < b) : (ratio a b).Holds (a/(b:ℝ)) := by
  have hh := round (a:=a*unit) hb
  rw [Nat.cast_mul,mul_div_right_comm,mul_div_cancel_right₀ _ unit_pos.ne'] at hh
  exact hh

theorem exactNum_holds (a : ℕ) : (exactNum a).Holds (read a) := ⟨le_rfl,le_rfl⟩

theorem Holds.plus (h : B.Holds x) (g : C.Holds y) : (B.plus C).Holds (x+y) := by
  simp only [Holds,Window.plus,read,Nat.cast_add,add_div] at *
  exact ⟨add_le_add h.1 g.1,add_le_add h.2 g.2⟩

theorem Holds.cmp (h : B.Holds x) (g : C.Holds y) (he : B.hi ≤ C.lo) : x ≤ y :=
  h.2.trans ((div_le_div_of_nonneg_right (by exact_mod_cast he) unit_pos.le).trans g.1)

end Window

open Window

def Dot.lightBox (o : Dot) (k : ℕ) := (ratio o.a scale).times (o.atGrid k)

theorem Dot.lightBox_holds (o : Dot) (k : ℕ) :
    (o.lightBox k).Holds (o.light (k/16)) :=
  (ratio_holds o.a (show 0 < scale by unfold scale; positivity)).times (o.grid_exp k)

def addBoxes (f : Dot → Window) : List Dot → Window
  | [] => ⟨0,0⟩
  | o::A => (f o).plus (addBoxes f A)

theorem collect_holds {G : Dot → Window} (A : List Dot) (hh : ∀ o, (G o).Holds (f o)) :
    (addBoxes G A).Holds (collect A f) := by
  induction A with
  | nil =>
    rw [collect_nil]; change read 0 ≤ 0 ∧ (0:ℝ) ≤ read 0
    rw [read,Nat.cast_zero,zero_div]; exact ⟨le_rfl,le_rfl⟩
  | cons o A ih =>
    rw [addBoxes,collect_cons]
    exact (hh o).plus ih

end QXY.Mosaic
