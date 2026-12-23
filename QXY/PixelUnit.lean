module

public import QXY.Envelope
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Outward rounding of nonnegative real intervals in units of two to the power minus 736. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Mosaic

open QXY.Ray QXY.Pulse Real

variable {a b c d k l n i j r s : ℕ} {x y z t h u v q : ℝ}

def unit : ℕ := 2^736
theorem unit_pos : (0:ℝ) < unit := by unfold unit; positivity
def read (a : ℕ) : ℝ := a / (unit:ℝ)
theorem read_nn (a : ℕ) : 0 ≤ read a := by unfold read; positivity
theorem read_unit : read unit = 1 := div_self unit_pos.ne'

structure Window where
  lo : ℕ
  hi : ℕ

namespace Window

variable {A B : Window}
def Holds (A : Window) (x : ℝ) := read A.lo ≤ x ∧ x ≤ read A.hi

theorem Holds.nn (ha : A.Holds x) : 0 ≤ x := (read_nn _).trans ha.1

def sample (a b : ℕ) := a/b
theorem round (hb : 0 < b) :
    read (sample a b) ≤ a / (b:ℝ) / unit ∧
    a / (b:ℝ) / unit ≤ read (sample a b + 1) := by
  have hp : (0:ℝ) < b := by exact_mod_cast hb
  rw [read,read]
  constructor <;> apply div_le_div_of_nonneg_right _ unit_pos.le
  · rw [le_div_iff₀ hp]
    exact_mod_cast Nat.div_mul_le_self a b
  rw [div_le_iff₀ hp]
  exact_mod_cast (Nat.lt_mul_div_succ a hb).le.trans_eq (Nat.mul_comm ..)

def times (A B : Window) : Window :=
  ⟨(A.lo*B.lo) >>> 736,((A.hi*B.hi) >>> 736)+1⟩

set_option exponentiation.threshold 800 in
theorem Holds.times (ha : A.Holds x) (hb : B.Holds y) :
    (A.times B).Holds (x*y) := by
  have he (a b : ℕ) : (↑(a*b:ℕ) / (unit:ℝ) / unit) = read a * read b := by
    rw [read,read,Nat.cast_mul]; ring
  have hp : 0 < unit := by unfold unit; positivity
  have h₁ := (round (a:=A.lo*B.lo) hp).1
  have h₂ := (round (a:=A.hi*B.hi) hp).2
  rw [he] at h₁ h₂
  simp only [Holds,Window.times,Nat.shiftRight_eq_div_pow]
  exact ⟨h₁.trans (mul_le_mul ha.1 hb.1 (read_nn _) ha.nn),
    (mul_le_mul ha.2 hb.2 hb.nn (read_nn _)).trans h₂⟩

end Window

end QXY.Mosaic
