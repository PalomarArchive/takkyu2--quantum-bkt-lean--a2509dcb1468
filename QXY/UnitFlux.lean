module

public import QXY.CurrentSym
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Unit winding in either direction costs exactly one unit of squared current. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Dipole

open QXY.Ray

variable {n : ℕ}

def bandHeight (n : ℕ) : Surface n := fun x => profile (side n) x.2.val

theorem band_forward (x : Site n) :
    (row n (side n) + rot n (bandHeight n)) (x,false) = (side n:ℝ)⁻¹ := by
  have h : 0 < side n := by unfold side; omega
  have ht := spread_row (d:=side n) (n:=n) le_rfl x.2
  simp only [Pi.add_apply,row,Bool.false_eq_true,ite_false,rot_at,tailH,headH,bandHeight,
    step,ite_true,Prod.snd_sub,x.1.val_lt,true_and]
  simpa only [h,true_and,ite_eq_left x.2.val_lt] using ht

theorem band_cross (x : Site n) :
    (row n (side n) + rot n (bandHeight n)) (x,true) = 0 := by
  simp [row,rot_at,bandHeight,step]

theorem band_energy (n : ℕ) :
    Ray.energy (row n (side n) + rot n (bandHeight n)) = 1 := by
  rw [Ray.energy,Fintype.sum_prod_type]
  simp only [Fintype.sum_bool,band_forward,band_cross,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
    zero_pow,zero_add,sum_const,card_univ,card_site,nsmul_eq_mul,Nat.cast_pow]
  have h : 0 < (side n:ℝ) := by unfold side; positivity
  field_simp

theorem band_closed (x : Site n) : source x (row n (side n)) = 0 := by
  simp [source,row,step,ZMod.val_lt]

theorem band_flux (n : ℕ) : flux n (row n (side n)) = 1 := by
  simp [flux,row,ZMod.val_lt,bit]

def directed (i : Bool) (v : Stream n) := if i then flip v else v
def periodSum (n : ℕ) (i : Bool) (v : Stream n) := flux n (directed i v)
def loop (n : ℕ) (i : Bool) := directed i (row n (side n))
def spreadHeight (n : ℕ) (i : Bool) :=
  if i then flipH (bandHeight n) else bandHeight n

theorem periodSum_add (i : Bool) (v w : Stream n) :
    periodSum n i (v+w) = periodSum n i v + periodSum n i w := by
  have he : directed i (v+w) = directed i v + directed i w := by cases i <;> rfl
  rw [periodSum,he,map_add]
  rfl

theorem periodSum_rot (i : Bool) (f : Surface n) : periodSum n i (rot n f) = 0 := by
  have h (g : Surface n) : flux n (rot n g) = 0 := by
    rw [← curl_lift,flux_curl (periodic g),Int.cast_zero]
  cases i <;> simp [periodSum,directed,flip_rot,h]

theorem loop_unit (n : ℕ) (i : Bool) : periodSum n i (loop n i) = 1 := by
  cases i <;> simp [periodSum,loop,directed,band_flux]

theorem loop_closed (i : Bool) (x : Site n) : source x (loop n i) = 0 := by
  cases i <;> simp [loop,directed,flip_source,band_closed]

theorem loop_integer (n : ℕ) (i : Bool) : IntegerFlow (loop n i) := by
  intro e
  cases i
  · exact row_integer n _ e
  exact row_integer n _ (e.1.swap,!e.2)

theorem loop_energy (n : ℕ) (i : Bool) :
    Ray.energy (loop n i + rot n (spreadHeight n i)) = 1 := by
  cases i
  · exact band_energy n
  change Ray.energy (flip (row n (side n)) + rot n (flipH (bandHeight n))) = 1
  rw [← flip_rot]
  exact (flip_energy (row n (side n) + rot n (bandHeight n))).trans (band_energy n)

def around (n : ℕ) (i : Bool) : Trial (loop n i) 8 where
  start := spreadHeight n i
  point := 0
  support x _ _ := loop_closed i x
  pos := by norm_num
  low := by rw [loop_energy]

end QXY.Dipole
