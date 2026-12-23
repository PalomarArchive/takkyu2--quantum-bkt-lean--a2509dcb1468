module

public import QXY.FockBasis
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Compression to saturated particle-number sectors is multiplicative and commutes with the exponential. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Bose

open Matrix NormedSpace
open scoped Matrix.Norms.Operator

section

variable {n m k : ℕ} {K : Type} [Field K]

def Preserves (A : Matrix (State m n) (State m n) K) :=
  ∀ σ τ, count σ ≠ count τ → A σ τ = 0

def Restricts (h : k ≤ m) (A : Matrix (State m n) (State m n) K)
    (B : Matrix (Sector n k) (Sector n k) K) :=
  ∀ σ τ, A (inBox h σ) (inBox h τ) = B σ τ

variable {h : k ≤ m} {A C : Matrix (State m n) (State m n) K}
  {B D : Matrix (Sector n k) (Sector n k) K}

theorem Restricts.mul (ha : Restricts h A B) (hc : Restricts h C D) (hp : Preserves A) :
    Restricts h (A*C) (B*D) := by
  intro σ τ
  rw [Matrix.mul_apply,Matrix.mul_apply,count_sum h _ (fun ρ hρ => mul_eq_zero_of_left
    (hp _ _ (by rw [inBox_count]; exact Ne.symm hρ)) _)]
  exact sum_congr rfl fun ρ _ => by rw [ha,hc]

theorem Restricts.powers (ha : Restricts h A B) (hp : Preserves A) (l : ℕ) :
    Restricts h (A^l) (B^l) := by
  induction l with
  | zero =>
    intro σ τ
    rw [pow_zero,pow_zero,Matrix.one_apply,Matrix.one_apply]
    simp only [(inBox_inj h).eq_iff]
  | succ l ih =>
    rw [pow_succ',pow_succ']
    exact ha.mul ih hp

theorem Restricts.smul (ha : Restricts h A B) (t : K) : Restricts h (t • A) (t • B) :=
  fun σ τ => congrArg (t * ·) (ha σ τ)

theorem Preserves.smul (hp : Preserves A) (t : K) : Preserves (t • A) := by
  intro σ τ he
  rw [Matrix.smul_apply,smul_eq_mul,hp σ τ he,mul_zero]

theorem Preserves.mul (ha : Preserves A) (hc : Preserves C) : Preserves (A*C) := by
  intro σ τ hστ
  rw [Matrix.mul_apply]
  refine sum_eq_zero fun ρ _ => ?_
  by_cases h : count σ = count ρ
  · rw [hc ρ τ (h ▸ hστ),mul_zero]
  rw [ha σ ρ h,zero_mul]

theorem Preserves.powers (ha : Preserves A) (l : ℕ) : Preserves (A^l) := by
  induction l with
  | zero =>
    intro σ τ he
    rw [pow_zero,Matrix.one_apply_ne (fun e => he (congrArg count e))]
  | succ l ih =>
    rw [pow_succ]
    exact ih.mul ha

end

variable {n m k : ℕ} {K : Type} [RCLike K]
  {h : k ≤ m} {A : Matrix (State m n) (State m n) K} {B : Matrix (Sector n k) (Sector n k) K}

theorem heat_entry {I : Type} [Fintype I] [DecidableEq I] (M : Matrix I I K) (σ τ : I) :
    HasSum (fun l : ℕ => (l.factorial : ℝ)⁻¹ • (M^l) σ τ) (exp M σ τ) :=
  (exp_series_hasSum_exp' (𝕂:=ℝ) M).map (entryLinearMap ℝ K σ τ)
    (continuous_id.matrix_elem σ τ)

theorem Restricts.heat (ha : Restricts h A B) (hp : Preserves A) :
    Restricts h (exp A) (exp B) := by
  intro σ τ
  refine HasSum.unique ?_ (heat_entry B σ τ)
  refine (heat_entry A (inBox h σ) (inBox h τ)).congr_fun fun l => ?_
  rw [ha.powers hp l]

theorem Preserves.heat (ha : Preserves A) : Preserves (exp A) := by
  intro σ τ hστ
  have he := heat_entry A σ τ
  simp only [ha.powers _ σ τ hστ,smul_zero] at he
  exact he.unique hasSum_zero

end QXY.Bose
