module

public import QXY.Tangent
public import QXY.RotateSign
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Normalized matrix expectations and monotonicity for a real nonnegative heat kernel. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Bose

open Matrix NormedSpace

variable {I : Type} [Fintype I] [DecidableEq I] {A B : Matrix I I ℝ} {r : ℝ}

def Metz (A : Matrix I I ℝ) := ∀ i j, i ≠ j → 0 ≤ A i j

theorem Metz.heat (h : Metz A) : PositiveEntries (exp A) := metzler_heat h

theorem Metz.boost (h : Metz A) :
    ∃ r : ℝ, PositiveEntries (A + r • (1 : Matrix I I ℝ)) := by
  obtain ⟨r,hr⟩ := (Set.finite_range (fun i => -A i i)).bddAbove
  refine ⟨r, fun i j => ?_⟩
  rw [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply]
  by_cases he : i = j
  · subst j
    rw [ite_eq_left rfl,mul_one]
    linarith only [show -A i i ≤ r from hr (Set.mem_range_self i)]
  rw [ite_eq_right he,mul_zero,add_zero]
  exact h i j he

theorem Metz.positive [Nonempty I] (h : Metz A) : 0 < (exp A).trace := by
  obtain ⟨r,hr⟩ := h.boost
  have he := hr.trace_exp_pos
  rw [Matrix.exp_add_of_commute _ _ ((Commute.one_right _).smul_right _),
    exp_scalar_r,Matrix.mul_smul,mul_one,trace_smul,smul_eq_mul] at he
  exact pos_of_mul_pos_right he (Real.exp_pos _).le

def avg (A : Matrix I I ℝ) : Matrix I I ℝ →ₗ[ℝ] ℝ where
  toFun B := (exp A * B).trace / (exp A).trace
  map_add' B C := by rw [Matrix.mul_add,trace_add,add_div]
  map_smul' r B := by rw [Matrix.mul_smul,trace_smul,smul_eq_mul,RingHom.id_apply,
    smul_eq_mul,mul_div_assoc]

theorem avg_apply (A B : Matrix I I ℝ) : avg A B = (exp A * B).trace / (exp A).trace := rfl

theorem avg_nn (ha : Metz A) (hb : PositiveEntries B) : 0 ≤ avg A B :=
  div_nonneg (ha.heat.mul hb).trace ha.heat.trace

theorem avg_one [Nonempty I] (ha : Metz A) : avg A 1 = 1 := by
  rw [avg_apply,mul_one,div_self ha.positive.ne']

theorem cost_log [Nonempty I] (ha : Metz A) (hb : Metz B) (hs : A.IsSymm) (ht : B.IsSymm) :
    avg A (B-A) ≤ Real.log ((exp B).trace / (exp A).trace) := by
  rw [avg_apply,div_le_iff₀ ha.positive]
  apply tangent hs ht
  rw [Real.exp_log (div_pos hb.positive ha.positive),div_mul_cancel₀ _ ha.positive.ne']

theorem cost_top [Nonempty I] (ha : Metz A) (hb : Metz B) (hs : A.IsSymm) (ht : B.IsSymm)
    (k : (exp B).trace ≤ Real.exp r * (exp A).trace) :
    avg A (B-A) ≤ r := by
  exact (cost_log ha hb hs ht).trans ((Real.log_le_iff_le_exp
    (div_pos hb.positive ha.positive)).mpr ((div_le_iff₀ ha.positive).mpr k))

theorem cost_bottom [Nonempty I] (ha : Metz A) (hb : Metz B) (hs : A.IsSymm) (ht : B.IsSymm)
    (h : avg B (B-A) ≤ r) :
    (exp B).trace ≤ Real.exp r * (exp A).trace := by
  have hk := cost_log hb ha ht hs
  rw [← neg_sub B A,map_neg,← inv_div (exp B).trace (exp A).trace,Real.log_inv] at hk
  exact (div_le_iff₀ ha.positive).mp ((Real.log_le_iff_le_exp
    (div_pos hb.positive ha.positive)).mp ((neg_le_neg_iff.mp hk).trans h))

theorem metz_mono [Nonempty I] (ha : Metz A) (hb : Metz B) (hs : A.IsSymm) (ht : B.IsSymm)
    (h : PositiveEntries (B-A)) : (exp A).trace ≤ (exp B).trace := by
  have hh := (avg_nn ha h).trans (cost_log ha hb hs ht)
  rw [Real.log_nonneg_iff (div_pos hb.positive ha.positive),le_div_iff₀ ha.positive,one_mul] at hh
  exact hh

end QXY.Bose
