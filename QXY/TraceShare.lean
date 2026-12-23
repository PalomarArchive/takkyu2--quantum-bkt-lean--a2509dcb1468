module

public import QXY.BandProduct
public import QXY.BoxPair
public import QXY.CartHeat
public import QXY.BandOuter
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A trace budget that composes by adding the lengths of the time intervals. -/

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

def Share (Z r : ℝ) (A : Matrix D D ℝ) :=
  ∃ F, Band Z F ∧ F r = complexify A

theorem Share.mul (hz : 0 < Z) (hr : 0 < r) (hs : 0 ≤ s) (h : Share Z r A) (k : Share Z s B) :
    Share Z (r+s) (A*B) := by
  obtain ⟨F,hF,hf⟩ := h
  obtain ⟨G,hG,hg⟩ := k
  have ht := add_pos_of_pos_of_nonneg hr hs
  have hw := hF.times hG hz (div_nonneg hr.le ht.le) (div_nonneg hs ht.le)
    (by rw [← add_div,div_self ht.ne'])
  refine ⟨_,hw,?_⟩
  rw [← Complex.ofReal_mul,← Complex.ofReal_mul,div_mul_cancel₀ _ ht.ne',
    div_mul_cancel₀ _ ht.ne',hf,hg,map_mul]

theorem Share.bound (h : Share Z 1 A) : A.trace ≤ Z := by
  obtain ⟨F,hF,hf⟩ := h
  have he := hF.right 1 Complex.one_re 1 identity_rotation
  rw [Complex.ofReal_one] at hf
  rw [mul_one,hf,complexify_trace,Complex.norm_real,Real.norm_eq_abs] at he
  exact (le_abs_self _).trans he

theorem complex_star (A : Matrix D D ℝ) : (complexify A)ᴴ = complexify Aᵀ := by
  ext i j
  simp [complexify_apply]

theorem complex_adjoint (hA : A.IsSymm) : (complexify A).IsHermitian := by
  rw [IsHermitian,complex_star,hA.eq]

theorem share_exp [Nonempty D] (h : (exp (symmPart A)).trace ≤ Z) (r : ℝ) :
    Share Z r (exp (r • A)) := by
  let B := symmPart A
  let C := r • (A-B)
  have hb : B.IsSymm := by
    rw [IsSymm,show B = symmPart A from rfl,symmPart,transpose_add,transpose_smul,
      transpose_smul,transpose_transpose,add_comm]
  have hc : (complexify C)ᴴ = -complexify C := by
    rw [complex_star,← map_neg]
    congr 1
    unfold C B symmPart
    rw [transpose_smul,transpose_sub,transpose_add,transpose_smul,transpose_smul,
      transpose_transpose]
    module
  refine ⟨_,flowing_band (complex_adjoint hb) hc ?_,?_⟩
  · rw [← complexify_exp,complexify_trace,Complex.ofReal_re]
    exact h
  rw [flowing,pencil,← complexify_smul,← map_add,complexify_exp,
    show r • B+C = r • A by unfold C; module]

end QXY.Mark
