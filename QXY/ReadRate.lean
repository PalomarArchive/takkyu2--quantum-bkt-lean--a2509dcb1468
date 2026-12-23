module

public import QXY.ReadLedger
public import QXY.RationalRate
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Normalize the integer inequalities, retaining one-sided rounding of both sums. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Pulse

open QXY.Ray QXY.Rough
namespace Sheet
variable (L : Sheet)

structure Correct : Prop where
  den : 0 < L.d
  ratePos : 0 < L.rate
  rateCap : L.rate ≤ 5
  qualityPos : 1 ≤ L.quality
  strongPos : 0 < L.r
  weakPos : 0 < L.u
  strongLt : L.r < L.s
  weakLt : L.u < L.v
  strongOK : valid L.strong = true
  weakOK : valid L.weak = true
  grid : ∀ j, j ≤ 48 → L.Row j

def good : ℝ := 1 - 1/(L.quality:ℝ)

variable (H : L.Correct) {j : ℕ} {x : ℝ}
include H

theorem good_bounds : 0 ≤ L.good ∧ L.good ≤ 1 := by
  have hp : 1 ≤ (L.quality:ℝ) := by exact_mod_cast H.qualityPos
  rw [good]
  exact ⟨sub_nonneg.mpr (one_div_le_one_div_of_le zero_lt_one hp |>.trans_eq (div_one _)),
    sub_le_self _ (by positivity)⟩

theorem bulk_pos (j : ℕ) : 0 < (L.bulk j:ℝ) := by
  have hs := Nat.zero_lt_of_lt H.strongLt
  have hv := Nat.zero_lt_of_lt H.weakLt
  unfold bulk radix resolution
  positivity

theorem upper {j : ℕ} (h : L.Row j) (he : x * L.bulk j ≤ L.ceilAt j) :
    x ≤ L.prefixSum j 14 := by
  have hu := Nat.cast_le (α:=ℝ) |>.mpr h.upper
  rw [Nat.cast_mul,Nat.cast_mul,← L.prefixSum_spec H.den] at hu
  apply le_of_mul_le_mul_right _ (mul_pos (L.bulk_pos H j) (L.bot_pos H.den j 14))
  linarith only [hu,mul_le_mul_of_nonneg_right he (L.bot_pos H.den j 14).le]

theorem tail {j : ℕ} (h : L.Row j) (hj : 48 ≤ j)
    (he : x * L.bulk j ≤ L.ceilAt j) : x ≤ poisson L.rate j := by
  have hu := Nat.cast_le (α:=ℝ) |>.mpr (h.last hj)
  push_cast at hu
  have hd := H.den
  rw [poisson,rate,div_pow,le_div_iff₀ (by positivity),le_div_iff₀' (by positivity)]
  apply le_of_mul_le_mul_right _ (L.bulk_pos H j)
  linarith only [hu,mul_le_mul_of_nonneg_right he
    (show 0 ≤ (j.factorial:ℝ)*L.d^j by positivity)]

theorem lower (h : L.Row j) (hj : j ≤ 42) (he : L.floorAt j ≤ x * L.bulk j) :
    L.good * (L.prefixSum j 14 + L.term j 14) ≤ x := by
  have hu := Nat.cast_le (α:=ℝ) |>.mpr (h.lower hj)
  have hm : 0 < (L.quality:ℝ) := by exact_mod_cast H.qualityPos
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub H.qualityPos,Nat.cast_one] at hu
  push_cast at hu
  rw [← L.prefixSum_spec H.den,show j+28=j+2*14 by omega,← L.term_spec H.den] at hu
  apply le_of_mul_le_mul_right _ (mul_pos (L.bulk_pos H j) (mul_pos hm (L.bot_pos H.den j 14)))
  have heq : L.good * (L.quality:ℝ) = (L.quality:ℝ) - 1 := by
    unfold good
    field_simp
  have h₁ := mul_le_mul_of_nonneg_right he (mul_pos hm (L.bot_pos H.den j 14)).le
  simp only [mul_assoc] at hu
  calc
    _ = (L.good * (L.quality:ℝ)) * (L.prefixSum j 14 * L.bot j 14 +
        L.term j 14 * L.bot j 14) * L.bulk j := by ring
    _ ≤ _ := by rw [heq]; linarith only [hu,h₁]

end Sheet

end QXY.Pulse
