module

public import QXY.DifferenceLaw
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The spare term from shifting the opposite count controls the endpoint at zero. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Ray

variable {d : ℤ → ℝ}

def accommodate (d : ℤ → ℝ) (j k : ℤ) :=
  (1+softness)*(pairWt d (j-1) k + softness*pairWt d (j-1) (k+1))

theorem accommodate_nn (h : CountLaw d) (j k : ℤ) : 0 ≤ accommodate d j k :=
  mul_nonneg (add_nonneg zero_le_one soft_pos.le)
    (add_nonneg (h.pair_nn ..) (mul_nonneg soft_pos.le (h.pair_nn ..)))

theorem spare (h : CountLaw d) (k j : ℤ)
    (hl : d (k+j)*d k ≤ softness*(d (k+j+1)*d (k+1))) :
    pairWt d j k ^ 2 ≤ accommodate d j k * pairWt d (j+1) k := by
  have hh := h.pair_nn (j-1) k
  have hk := h.pair_nn (j-1) (k+1)
  have hs : softness * pairWt d (j-1) (k+1) ≤ accommodate d j k := by
    have h₁ := mul_nonneg soft_pos.le hk
    exact le_trans (le_add_of_nonneg_left hh)
      (le_mul_of_one_le_left (add_nonneg hh h₁) (le_add_of_nonneg_right soft_pos.le))
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hs (h.pair_nn ..))
  have hw := mul_le_mul_of_nonneg_right hl (h.pair_nn j k)
  unfold pairWt at *
  rw [show k+1+(j-1) = k+j by omega,← add_assoc k j 1]
  linarith

theorem single_pair (h : CountLaw d) (hb : Broad d) {j : ℤ} (hj : 0 ≤ j) (k : ℤ) :
    pairWt d j k^2 ≤ accommodate d j k * pairWt d (j+1) k := by
  rcases lt_or_ge k 0 with hk|hk
  · have hz : pairWt d j k = 0 := by rw [pairWt,h.off _ hk,mul_zero]
    rw [hz,zero_pow (by decide : 2 ≠ 0)]
    exact mul_nonneg (accommodate_nn h _ _) (h.pair_nn ..)
  rcases hb (k+j) (by omega) with hh|hh
  · have hl : (1+softness)*pairWt d (j-1) k ≤ accommodate d j k :=
      mul_le_mul_of_nonneg_left (le_add_of_nonneg_right
        (mul_nonneg soft_pos.le (h.pair_nn ..))) (add_nonneg zero_le_one soft_pos.le)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hl (h.pair_nn ..))
    unfold pairWt
    rw [show k+(j-1) = k+j-1 by omega,← add_assoc k j 1]
    linarith [mul_le_mul_of_nonneg_right hh (sq_nonneg (d k))]
  exact spare h k j (hh k hk (by omega))

theorem accommodate_sum (h : CountLaw d) (j : ℤ) :
    HasSum (accommodate d j) ((1+softness)^2 * difference d (j-1)) := by
  have h₁ := h.pair_sum (j-1)
  have h₂ := (Equiv.addRight (1:ℤ)).hasSum_iff.mpr h₁
  rw [show (1+softness)^2 * difference d (j-1) =
      (1+softness)*(difference d (j-1)+softness*difference d (j-1)) by ring]
  exact (h₁.add (h₂.mul_left softness)).mul_left (1+softness)

theorem difference_gentle (h : CountLaw d) (hb : Broad d) : Gentle (difference d) := by
  have h₁ : ∀ j : ℤ, 0 ≤ j → difference d j ^ 2 ≤
      (1+softness)^2 * (difference d (j-1)*difference d (j+1)) := by
    intro j hj
    rw [← mul_assoc]
    exact sum_cauchy (h.pair_sum j) (accommodate_sum h j) (h.pair_sum (j+1))
      (h.difference_pos _) (accommodate_nn h _) (h.pair_nn _) (single_pair h hb hj)
  refine ⟨h.difference_pos,fun j => ?_⟩
  rcases le_total 0 j with hj|hj
  · exact h₁ j hj
  have ht := h₁ (-j) (by omega)
  rw [show -j-1 = -(j+1) by omega,show -j+1 = -(j-1) by omega,diff_even,
    diff_even,diff_even,mul_comm (difference d (j+1))] at ht
  exact ht

end QXY.Ray
