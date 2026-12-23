module

public import QXY.FaceTicket
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Nonnegative rational comparisons. Invalid subtractions and divisions invalidate every dependent check. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Cascade

open QXY.Mark QXY.Ray QXY.Polar

variable {I : Type} {S T A B : Finset I} {i j : I} {w f g e d : I → ℝ} {b : I → I → ℝ}
    {m l : ℕ} {x y z : ℝ}
variable {M u r p a v D R : ℝ} {q φ ψ : Finset I → ℝ} {F : Mark.Field I}
  {t : I → ℝ} {k : I}
open Real
variable {W G C P V H L U : ℝ}

variable {N J K D₀ m₀ k₀ : ℕ} {a₀ : ℝ}

structure RQ where
  num : ℕ
  den : ℕ

namespace RQ

def nat (n : ℕ) : RQ := ⟨n,1⟩
def value (X : RQ) : ℝ := X.num / (X.den:ℝ)
def Ok (X : RQ) := 0 < X.den
def Is (X : RQ) (x : ℝ) := X.Ok → X.value = x
def Above (X : RQ) (x : ℝ) := X.Ok → 0 ≤ x ∧ x ≤ X.value

instance : Add RQ where
  add X Y := ⟨X.num*Y.den + Y.num*X.den,X.den*Y.den⟩
instance : Mul RQ where
  mul X Y := ⟨X.num*Y.num,X.den*Y.den⟩
instance : Sub RQ where
  sub X Y := ⟨X.num*Y.den - Y.num*X.den,
    if Y.num*X.den ≤ X.num*Y.den then X.den*Y.den else 0⟩
instance : Div RQ where
  div X Y := ⟨X.num*Y.den,if Y.den = 0 then 0 else X.den*Y.num⟩

def sqr (X : RQ) := X*X
def cube (X : RQ) := X*X*X
def below (X Y : RQ) : Bool :=
  0 < X.den && 0 < Y.den && X.num*Y.den ≤ Y.num*X.den
def smaller (X Y : RQ) : Bool :=
  0 < X.den && 0 < Y.den && X.num*Y.den < Y.num*X.den

variable {A' B' C' X Y Z : RQ} {a₁ a₂ b₁ b₂ : ℝ}

theorem nn (X : RQ) : 0 ≤ X.value := by unfold value; positivity
theorem exact_val (X : RQ) : X.Is X.value := fun _ => rfl

theorem given (n d : ℕ) : Is ⟨n,d⟩ ((n:ℝ)/d) := fun _ => rfl
theorem whole (n : ℕ) : (nat n).Is n := fun _ => by simp [value,nat]

theorem Is.above (hx : X.Is x) : X.Above x := fun hv => by
  rw [← hx hv]; exact ⟨nn _,le_rfl⟩

theorem factors {a b : ℕ} (h : 0 < a*b) : 0 < a ∧ 0 < b := by
  constructor
  · exact Nat.pos_of_ne_zero (fun he => by simp [he] at h)
  exact Nat.pos_of_ne_zero (fun he => by simp [he] at h)

theorem Is.add (hx : X.Is x) (hy : Y.Is y) : (X+Y).Is (x+y) := by
  intro ho
  obtain ⟨ha,hb⟩ := factors (show 0 < X.den*Y.den from ho)
  rw [← hx ha,← hy hb]
  change (↑(X.num*Y.den+Y.num*X.den):ℝ) / ↑(X.den*Y.den) = _
  unfold value
  push_cast
  field_simp

theorem Is.mul (hx : X.Is x) (hy : Y.Is y) : (X*Y).Is (x*y) := by
  intro ho
  obtain ⟨ha,hb⟩ := factors (show 0 < X.den*Y.den from ho)
  rw [← hx ha,← hy hb]
  change (↑(X.num*Y.num):ℝ) / ↑(X.den*Y.den) = _
  simp only [value,Nat.cast_mul,div_mul_div_comm]

theorem Is.sqr (hx : X.Is x) : X.sqr.Is (x^2) := by rw [sq]; exact hx.mul hx
theorem Is.cube (hx : X.Is x) : X.cube.Is (x^3) := by
  rw [pow_succ,sq]; exact (hx.mul hx).mul hx

theorem Is.sub (hx : X.Is x) (hy : Y.Is y) : (X-Y).Is (x-y) := by
  intro ho
  change 0 < (if Y.num*X.den ≤ X.num*Y.den then X.den*Y.den else 0) at ho
  split at ho
  next hh =>
    obtain ⟨ha,hb⟩ := factors ho
    rw [← hx ha,← hy hb]
    change (↑(X.num*Y.den-Y.num*X.den):ℝ) /
      ↑(if Y.num*X.den ≤ X.num*Y.den then X.den*Y.den else 0) = _
    rw [ite_eq_left hh,Nat.cast_sub hh]
    unfold value; push_cast; field_simp
  exact False.elim (lt_irrefl _ ho)

theorem Is.div (hx : X.Is x) (hy : Y.Is y) : (X/Y).Is (x/y) := by
  intro ho
  change 0 < (if Y.den=0 then 0 else X.den*Y.num) at ho
  split at ho
  · exact False.elim (lt_irrefl _ ho)
  next hh =>
    obtain ⟨ha,_⟩ := factors ho
    rw [← hx ha,← hy (Nat.pos_of_ne_zero hh)]
    change (↑(X.num*Y.den):ℝ) / ↑(if Y.den=0 then 0 else X.den*Y.num) = _
    simp only [ite_eq_right hh,value,Nat.cast_mul,div_eq_mul_inv,mul_inv_rev,inv_inv]
    ring

end RQ

end QXY.Cascade
