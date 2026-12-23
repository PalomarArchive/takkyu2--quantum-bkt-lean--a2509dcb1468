module

public import QXY.UnitaryCost
public import Mathlib.Analysis.Complex.Hadamard
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Trace interpolation on a vertical strip with unitary boundary conditions. -/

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

def hsBounded (F : ℂ → Matrix D D ℂ) :=
  ∃ b, 0 ≤ b ∧ ∀ z ∈ verticalClosedStrip 0 1, hs (F z) ≤ b

structure Band (Z : ℝ) (F : ℂ → Matrix D D ℂ) : Prop where
  smooth : Differentiable ℂ F
  finite : hsBounded F
  left : ∀ z : ℂ, z.re = 0 → Rotation (F z)
  right : ∀ z : ℂ, z.re = 1 → ∀ U, Rotation U → ‖(F z * U).trace‖ ≤ Z

omit [DecidableEq D] in
theorem bounded_mul (hF : hsBounded F) (hG : hsBounded G) : hsBounded (fun z => F z * G z) := by
  obtain ⟨a,ha,hF⟩ := hF
  obtain ⟨b,hb,hG⟩ := hG
  exact ⟨a*b,mul_nonneg ha hb,fun z hz =>
    (hs_times ..).trans (mul_le_mul (hF z hz) (hG z hz) (hs_nn _) ha)⟩

omit [DecidableEq D] in
theorem bounded_subst (hF : hsBounded F) {f : ℂ → ℂ}
    (hf : Set.MapsTo f (verticalClosedStrip 0 1) (verticalClosedStrip 0 1)) :
    hsBounded (fun z => F (f z)) := by
  obtain ⟨a,ha,h⟩ := hF
  exact ⟨a,ha,fun z hz => h _ (hf hz)⟩

theorem trace_diff (hF : Differentiable ℂ F) (U : Matrix D D ℂ) :
    Differentiable ℂ (fun z => (F z * U).trace) := by
  let t : Matrix D D ℂ →L[ℂ] ℂ := ⟨traceLinearMap D ℂ ℂ,
    (traceLinearMap D ℂ ℂ).continuous_of_finiteDimensional⟩
  exact t.differentiable.comp (hF.mul (differentiable_const U))

omit [DecidableEq D] in
theorem trace_has_bound (hF : hsBounded F) (U : Matrix D D ℂ) :
    BddAbove ((norm ∘ (fun z => (F z * U).trace)) '' verticalClosedStrip 0 1) := by
  obtain ⟨a,ha,hF⟩ := hF
  refine ⟨Real.sqrt (a*hs U),?_⟩
  rintro _ ⟨z,hz,rfl⟩
  exact Real.le_sqrt_of_sq_le ((trace_cs ..).trans (mul_le_mul_of_nonneg_right
    (hF z hz) (hs_nn _)))

theorem strip_cost (hp : 0 < Z) {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hb : BddAbove ((norm ∘ f) '' verticalClosedStrip 0 1))
    (hl : ∀ z : ℂ, z.re = 0 → ‖f z‖ ≤ Z) (hr : ∀ z : ℂ, z.re = 1 → ‖f z‖ ≤ Z)
    (hz : z ∈ verticalClosedStrip 0 1) : ‖f z‖ ≤ Z := by
  have he := norm_le_interp_of_mem_verticalClosedStrip₀₁' f hz hf.diffContOnCl hb hl hr
  rwa [← Real.rpow_add hp,sub_add_cancel,Real.rpow_one] at he

end QXY.Mark
