module

public import QXY.MassDef
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Isolation of the algebraic threshold and the sharp quadratic recursion coefficient. -/

@[expose] public section
noncomputable section

open Classical

namespace QXY

theorem threshold_coeff {a b : ℝ} (ha : isThreshold a) (hb : b ≤ a) :
    a * (1-b)^2 ≤ (2*(1-b)^2-1)^2 := by
  let A := (1-a)^2
  let B := (1-b)^2
  have h₁ : 1/2 < A := by
    unfold A
    nlinarith [ha.2.1]
  have h₂ : A ≤ B := by
    unfold A B
    nlinarith [ha.2.1]
  have h₃ : 0 ≤ (B-A)*(4*A*B-1) :=
    mul_nonneg (sub_nonneg.mpr h₂) (by nlinarith)
  have he : (2*A-1)^2 = a*A := ha.2.2
  change a * B ≤ (2*B-1)^2
  apply le_of_mul_le_mul_left _ (show 0 < A by linarith)
  linarith only [h₃, congrArg (· * B) he]

theorem threshold_unique {a b : ℝ} (ha : isThreshold a) (hb : isThreshold b) : a = b := by
  have h : ∀ x y, isThreshold x → isThreshold y → x ≤ y → y ≤ x := by
    intro x y hx hy hxy
    have ht := threshold_coeff hy hxy
    rw [hx.2.2] at ht
    exact le_of_mul_le_mul_right ht (by nlinarith [hx.2.1])
  rcases le_total a b with e|e
  · exact le_antisymm e (h _ _ ha hb e)
  · exact le_antisymm (h _ _ hb ha e) e

theorem alpha_spec : isThreshold alpha := by
  obtain ⟨a,ha⟩ := threshold_ex
  have h : {x | isThreshold x} = {a} := by
    ext x
    exact ⟨fun hx => threshold_unique hx ha, fun e => (show x = a from e).symm ▸ ha⟩
  rw [alpha, h, csInf_singleton]
  exact ha

theorem alpha_pos : 0 < alpha := lt_trans (by norm_num) alpha_spec.1
theorem alpha_lt : alpha < 1 := lt_trans alpha_spec.2.1 (by norm_num)

end QXY
