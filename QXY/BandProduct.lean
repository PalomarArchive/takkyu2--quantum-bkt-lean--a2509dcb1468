module

public import QXY.StripBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Joining time intervals by the three-lines theorem. -/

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

theorem combine_bands (hF : Band Z F) (hG : Band Z G) (hp : 0 < Z)
    {x y : ℂ} (hx : x ∈ verticalClosedStrip 0 1) (h : x.re+y.re=1)
    (hU : Rotation U) : ‖(F x * G y * U).trace‖ ≤ Z := by
  let f := fun w : ℂ => x+y-w
  let T := fun w => F w * G (f w)
  have h₁ : Differentiable ℂ T :=
    hF.smooth.mul (hG.smooth.comp ((differentiable_const _).sub differentiable_id))
  have h₂ : hsBounded T := by
    refine bounded_mul hF.finite (bounded_subst hG.finite ?_)
    intro w hw
    change w.re ∈ Set.Icc (0:ℝ) 1 at hw
    change (x+y-w).re ∈ Set.Icc (0:ℝ) 1
    rw [Complex.sub_re,Complex.add_re,h]
    constructor <;> linarith [hw.1,hw.2]
  have he : T x = F x * G y := by simp [T,f]
  rw [← he]
  refine strip_cost hp (trace_diff h₁ U) (trace_has_bound h₂ U) ?_ ?_ hx
  · intro w hw
    dsimp only [T]
    rw [Matrix.trace_mul_cycle, Matrix.trace_mul_comm]
    exact hG.right (f w) (by simp [f,hw,h]) _ (hU.mul (hF.left w hw))
  intro w hw
  dsimp only [T]
  rw [Matrix.mul_assoc]
  exact hF.right w hw _ ((hG.left _ (by simp [f,hw,h])).mul hU)

omit [DecidableEq D] in
theorem strip_mul (hr : r ∈ Set.Icc (0:ℝ) 1) :
    Set.MapsTo (fun z : ℂ => (r:ℂ)*z) (verticalClosedStrip 0 1) (verticalClosedStrip 0 1) := by
  intro z hz
  change z.re ∈ Set.Icc (0:ℝ) 1 at hz
  change ((r:ℂ)*z).re ∈ Set.Icc (0:ℝ) 1
  simpa using (show r*z.re ∈ Set.Icc (0:ℝ) 1 from
    ⟨mul_nonneg hr.1 hz.1,(mul_le_of_le_one_right hr.1 hz.2).trans hr.2⟩)

theorem Band.times (hF : Band Z F) (hG : Band Z G) (hp : 0 < Z)
    (hr : 0 ≤ r) (hs : 0 ≤ s) (h : r+s=1) :
    Band Z (fun z => F (r*z) * G (s*z)) := by
  have hr' := strip_mul (r:=r) ⟨hr,by linarith⟩
  have hs' := strip_mul (r:=s) ⟨hs,by linarith⟩
  refine ⟨(hF.smooth.comp ((differentiable_const _).mul differentiable_id)).mul
    (hG.smooth.comp ((differentiable_const _).mul differentiable_id)),
    bounded_mul (bounded_subst hF.finite hr') (bounded_subst hG.finite hs'),?_,?_⟩
  · intro z hz
    exact (hF.left _ (by simp [hz])).mul (hG.left _ (by simp [hz]))
  intro z hz U hU
  have hz' : z ∈ verticalClosedStrip 0 1 := by change z.re ∈ Set.Icc (0:ℝ) 1; simp [hz]
  exact combine_bands hF hG hp (hr' hz') (by simp [hz,h]) hU

end QXY.Mark
