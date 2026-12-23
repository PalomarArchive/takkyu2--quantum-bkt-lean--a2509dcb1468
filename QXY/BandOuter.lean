module

public import QXY.BandExp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Complex powers of two symmetric weights on the exterior time interval. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Mark

open Matrix NormedSpace
open scoped Matrix.Norms.Operator ComplexConjugate

variable {D : Type} [Fintype D] [DecidableEq D]
  {A B : Matrix D D ℝ} {X Y U : Matrix D D ℂ} {z : ℂ} {r s : ℝ}

open Complex.HadamardThreeLines

variable {Z : ℝ} {F G : ℂ → Matrix D D ℂ}

def wheel (X : Matrix D D ℂ) (z : ℂ) := exp (z • X)

theorem wheel_eq (X : Matrix D D ℂ) : wheel X = flowing X 0 := by
  funext z
  simp [wheel,flowing,pencil]

theorem wheel_smooth (X : Matrix D D ℂ) : Differentiable ℂ (wheel X) := by
  simpa only [wheel_eq] using flowing_smooth X 0

theorem wheel_unit (hx : X.IsHermitian) (hz : z.re = 0) :
    Rotation (wheel X z) := by
  simpa only [wheel_eq] using
    flowing_unit hx (Y:=0) (by simp) hz

theorem wheel_finite [Nonempty D] (hx : X.IsHermitian) :
    hsBounded (wheel X) := by
  simpa only [wheel_eq] using flowing_finite hx (Y:=0) (by simp)

theorem square_wheel (hx : X.IsHermitian) (hz : z.re = 1) :
    wheel X z * (wheel X z)ᴴ = exp (X+X) := by
  have h : z + star z = 2 := by apply Complex.ext <;> simp [hz]; ring
  rw [wheel,← Matrix.exp_conjTranspose,conjTranspose_smul,hx.eq,
    ← Matrix.exp_add_of_commute _ _ (((Commute.refl X).smul_left _).smul_right _),
    ← add_smul,h,two_smul ℂ X]

theorem square_wheel' (hx : X.IsHermitian) (hz : z.re = 1) :
    (wheel X z)ᴴ * wheel X z = exp (X+X) := by
  have h : star z + z = 2 := by apply Complex.ext <;> simp [hz]; ring
  rw [wheel,← Matrix.exp_conjTranspose,conjTranspose_smul,hx.eq,
    ← Matrix.exp_add_of_commute _ _ (((Commute.refl X).smul_left _).smul_right _),
    ← add_smul,h,two_smul ℂ X]

theorem hs_wheels (hx : X.IsHermitian) (hy : Y.IsHermitian) (hz : z.re = 1) :
    hs (wheel X z * wheel Y z) = (exp (X+X)*exp (Y+Y)).trace.re := by
  rw [hs_trace,conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc (wheel Y z),
    square_wheel hy hz,← Matrix.mul_assoc,Matrix.trace_mul_cycle,square_wheel' hx hz]

def housing (X Y : Matrix D D ℂ) (z : ℂ) := wheel X z * wheel Y z * wheel Y z * wheel X z

theorem housing_band [Nonempty D] (hx : X.IsHermitian) (hy : Y.IsHermitian)
    (h : (exp (X+X)*exp (Y+Y)).trace.re ≤ Z) : Band Z (housing X Y) := by
  have h₁ := wheel_finite hx
  have h₂ := wheel_finite hy
  refine ⟨(((wheel_smooth X).mul (wheel_smooth Y)).mul (wheel_smooth Y)).mul (wheel_smooth X),
    bounded_mul (bounded_mul (bounded_mul h₁ h₂) h₂) h₁,?_,?_⟩
  · intro z hz
    exact (((wheel_unit hx hz).mul (wheel_unit hy hz)).mul (wheel_unit hy hz)).mul (wheel_unit hx hz)
  intro z hz U hu
  rw [housing,Matrix.mul_assoc (wheel X z * wheel Y z)]
  refine unitary_pair hu ((hs_wheels hx hy hz).le.trans h) ?_
  rw [hs_wheels hy hx hz,trace_mul_comm]; exact h

end QXY.Mark
