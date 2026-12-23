module

public import QXY.LocalPrice
public import QXY.PaidCrop
public import QXY.HopPhase
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A magnetization test that protects both endpoints and their midpoint. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Mark

open QXY.Ray QXY.Rough

variable {m n : ℕ} {σ τ : State m n} {x : Site n} {c : ℝ}

def Ample (m : ℕ) := 1600 ≤ cap m
def enclosed (σ τ : State m n) (x : Site n) :=
  mz (σ x)^2 + mz (τ x)^2 ≤ 49/800 * cap m^2

theorem amplitude (hm : Ample m) (he : enclosed σ τ x) : (phase σ τ x).narrow := by
  have hp := cap_pos m
  unfold Ample at hm
  refine ⟨?_,?_⟩
  · change |(((σ x).val+(τ x).val:ℝ)/2 - spin m)/cap m| ≤ _
    rw [abs_div,abs_of_pos hp,div_le_iff₀ hp]
    apply le_of_sq_le_sq _ (by positivity)
    rw [sq_abs]
    have hh := sq_nonneg (mz (σ x) - mz (τ x))
    unfold enclosed at he
    unfold mz at hh he
    nlinarith
  change 1/(2*cap m) ≤ _
  rw [div_le_iff₀ (by positivity)]
  linarith

theorem outside_measure (hm : Ample m) (hc : 1 ≤ span m+c) (he : ¬enclosed σ τ x) :
    22 ≤ measuredPair (span m) c σ τ x := by
  have hp := cap_pos m
  unfold Ample at hm
  have hh : span m ≤ 1/1000 := by
    rw [span,div_le_iff₀ (by positivity)]
    nlinarith
  have hf : 999/1000 ≤ c/(span m+c) := (le_div_iff₀ (by linarith)).mpr (by linarith)
  have hg : 45 ≤ vigour (σ x) + vigour (τ x) := by
    rw [vigour,vigour,sub_add_sub_comm,← add_div,le_sub_iff_add_le,le_div_iff₀ (by positivity)]
    unfold enclosed at he
    nlinarith [mul_le_mul_of_nonneg_right hm hp.le]
  unfold measuredPair
  nlinarith

theorem inside_measure (he : enclosed σ τ x) {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1) :
    |((σ x).val:ℝ) + ((τ x).val - ((σ x).val:ℝ))*t - spin m| ≤ cap m/4 := by
  have hp := cap_pos m
  unfold enclosed at he
  have h₀ : |mz (σ x)| ≤ cap m/4 := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [sq_abs]
    nlinarith [sq_nonneg (mz (τ x))]
  have h₁ : |mz (τ x)| ≤ cap m/4 := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [sq_abs]
    nlinarith [sq_nonneg (mz (σ x))]
  rw [abs_le] at h₀ h₁ ⊢
  unfold mz at h₀ h₁
  constructor
  · linarith [mul_le_mul_of_nonneg_right h₀.1 (sub_nonneg.mpr hu),
      mul_le_mul_of_nonneg_right h₁.1 ht]
  linarith [mul_le_mul_of_nonneg_right h₀.2 (sub_nonneg.mpr hu),
    mul_le_mul_of_nonneg_right h₁.2 ht]

theorem span_paid (m : ℕ) : span m * cap m ^ 2 = 12 :=
  div_mul_cancel₀ _ (pow_pos (cap_pos m) _).ne'

end QXY.Mark
