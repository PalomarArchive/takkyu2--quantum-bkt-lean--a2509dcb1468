module

public import QXY.StripBound
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A matrix exponential with fixed skew part interpolates between rotations and a symmetric thermal trace. -/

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

def pencil (X Y : Matrix D D ℂ) (z : ℂ) := z • X + Y
def flowing (X Y : Matrix D D ℂ) (z : ℂ) := exp (pencil X Y z)

omit [Fintype D] [DecidableEq D] in
theorem pencil_adj (hx : X.IsHermitian) (hy : Yᴴ = -Y) (z : ℂ) :
    pencil X Y z + (pencil X Y z)ᴴ = (2*(z.re:ℂ)) • X := by
  rw [pencil,conjTranspose_add,conjTranspose_smul,hx.eq,hy,
    add_add_add_comm,add_neg_cancel,add_zero,← add_smul]
  congr 1
  apply Complex.ext <;> simp
  ring

theorem flowing_smooth (X Y : Matrix D D ℂ) : Differentiable ℂ (flowing X Y) := by
  have h : Differentiable ℂ (pencil X Y) := by unfold pencil; fun_prop
  exact (show Differentiable ℂ (exp : Matrix D D ℂ → Matrix D D ℂ) from
    fun x => (exp_analytic x).differentiableAt).comp h

variable (hx : X.IsHermitian) (hy : Yᴴ = -Y)
include hx hy

theorem flowing_finite [Nonempty D] : hsBounded (flowing X Y) := by
  let f := fun t : ℝ => (exp ((2*(t:ℂ)) • X)).trace.re
  have hc : Continuous f := by
    have hs : Continuous (fun t : ℝ => exp ((2*(t:ℂ)) • X)) := exp_continuous.comp (by fun_prop)
    exact Complex.continuous_re.comp hs.matrix_trace
  obtain ⟨a,_,ha⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr zero_le_one) hc.continuousOn
  refine ⟨max (f a) 0,le_max_right ..,fun z hz => ?_⟩
  have ht := hs_exponential (pencil X Y z)
  rw [pencil_adj hx hy] at ht
  exact ht.trans ((ha (show z.re ∈ Set.Icc (0:ℝ) 1 from hz)).trans (le_max_left ..))

theorem flowing_unit (hz : z.re = 0) : Rotation (flowing X Y z) := by
  apply exp_rotation
  have h := pencil_adj hx hy z
  rw [hz,Complex.ofReal_zero,mul_zero,zero_smul] at h
  exact neg_eq_of_add_eq_zero_right h |>.symm

theorem flowing_cost [Nonempty D] (hz : z.re = 1) (hu : Rotation U) :
    ‖(flowing X Y z * U).trace‖ ≤ (exp X).trace.re := by
  let H := (1/2:ℂ) • pencil X Y z
  have hh : exp H * exp H = flowing X Y z := by
    rw [← Matrix.exp_add_of_commute _ _ (Commute.refl _)]
    unfold H
    rw [← add_smul,add_halves,one_smul]; rfl
  have he : H+Hᴴ = X := by
    unfold H
    rw [conjTranspose_smul,star_div₀,star_one,star_ofNat,← smul_add,pencil_adj hx hy,hz,
      Complex.ofReal_one,mul_one,smul_smul,one_div,inv_mul_cancel₀ (by norm_num),one_smul]
  have ht := hs_exponential H
  rw [he] at ht
  rw [← hh]
  exact unitary_pair hu ht ht

theorem flowing_band [Nonempty D] (h : (exp X).trace.re ≤ Z) :
    Band Z (flowing X Y) :=
  ⟨flowing_smooth X Y,flowing_finite hx hy,fun _ => flowing_unit hx hy,
    fun _ hz _ hu => (flowing_cost hx hy hz hu).trans h⟩

end QXY.Mark
