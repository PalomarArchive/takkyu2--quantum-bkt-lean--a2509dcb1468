module

public import QXY.TraceShare
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A common bound on a magnetic endpoint insertion and a directed perturbation in the intervening interval. -/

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

theorem wheel_half (X : Matrix D D ℝ) (r : ℝ) :
    wheel (complexify ((1/2:ℝ) • X)) r = complexify (exp ((r/2) • X)) := by
  rw [wheel,← complexify_smul,smul_smul,mul_one_div,complexify_exp]

theorem share_outer [Nonempty D] (ha : A.IsSymm) (hb : B.IsSymm)
    (h : (exp A * exp B).trace ≤ Z) (r : ℝ) :
    Share Z r (exp ((r/2) • A) * exp (r • B) * exp ((r/2) • A)) := by
  refine ⟨_,housing_band (complex_adjoint (ha.smul (1/2:ℝ)))
    (complex_adjoint (hb.smul (1/2:ℝ))) ?_,?_⟩
  · rw [← map_add,← map_add,← add_smul,← add_smul,add_halves,one_smul,one_smul,
      ← complexify_exp,← complexify_exp,← map_mul,complexify_trace,Complex.ofReal_re]
    exact h
  rw [housing,wheel_half,wheel_half,← map_mul,← map_mul,← map_mul,
    Matrix.mul_assoc _ (exp ((r/2) • B)) (exp ((r/2) • B)),
    ← Matrix.exp_add_of_commute _ _ (Commute.refl _),← add_smul,add_halves]

variable {a c t ρ : ℝ} {E : Matrix D D ℝ}

theorem share_inner [Nonempty D] (ha : A.IsSymm) (he : Bound E ρ)
    (ht : 0 < t) (a : ℝ) :
    Share (exp (t • A)).trace (a/t) (Real.exp (-(ρ*a)) • exp (a • (A+E))) := by
  have h := share_exp (end_cost ha he ht.le) (a/t)
  rwa [smul_smul,div_mul_cancel₀ _ ht.ne',trim] at h

theorem joined_time [Nonempty D] (ha : 0 < a) (hc : 0 ≤ c)
    (hA : A.IsSymm) (hB : B.IsSymm) (hE : Bound E ρ)
    (hZ : 0 < (exp ((a+c) • A)).trace)
    (h : (exp B * exp ((a+c) • A)).trace ≤ (exp ((a+c) • A)).trace) :
    (exp (a • (A+E)) * (exp ((c/(a+c)/2) • B) * exp (c • A) *
      exp ((c/(a+c)/2) • B))).trace ≤ Real.exp (ρ*a) * (exp ((a+c) • A)).trace := by
  have ht := add_pos_of_pos_of_nonneg ha hc
  have hh := share_outer hB (hA.smul _) h (c/(a+c))
  rw [smul_smul,div_mul_cancel₀ _ ht.ne'] at hh
  have hk := Share.mul hZ (div_pos ha ht) (div_nonneg hc ht.le) (share_inner hA hE ht a) hh
  rw [← add_div,div_self ht.ne'] at hk
  have hu := hk.bound
  rwa [Matrix.smul_mul,trace_smul,smul_eq_mul,Real.exp_neg,inv_mul_le_iff₀ (Real.exp_pos _)] at hu

end QXY.Mark
