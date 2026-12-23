module

public import QXY.CircleModes
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The cycle inequality for arbitrary functions on a discrete perimeter. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Rings

open QXY.Ray

open Complex ZMod
variable {N : ℕ} [NeZero N]

theorem cycle_gap (h : 16 ≤ N) (x : ZMod N → ℝ) (hx : ∑ i, x i = 0) :
    ((622/100:ℝ)/N)^2 * ∑ i, (x i)^2 ≤ ∑ i, (x (i+1) - x i)^2 := by
  have hn : 0 < (N:ℝ) := by exact_mod_cast NeZero.pos _
  apply le_of_mul_le_mul_left _ hn
  change (N:ℝ) * (_ * _) ≤ N*∑ i, advance x i ^ 2
  rw [mul_left_comm,← mode_parseval,← mode_parseval,mul_sum]
  refine sum_le_sum fun k _ => ?_
  rw [mode_step,map_mul]
  by_cases hk : k = 0
  · subst k
    have he : modes x 0 = 0 := by
      rw [modes,dft_apply_zero,← ofReal_sum,hx,ofReal_zero]
    rw [he,map_zero,mul_zero,mul_zero]
  exact mul_le_mul_of_nonneg_right (ring_frequency h hk) (normSq_nonneg _)

def mean (x : ZMod N → ℝ) := (∑ i, x i) / (N:ℝ)

theorem centered_gap (h : 16 ≤ N) (x : ZMod N → ℝ) :
    ((622/100:ℝ)/N)^2 * ∑ i, (x i - mean x)^2 ≤ ∑ i, (x (i+1)-x i)^2 := by
  have hh : ∑ i, (x i - mean x) = 0 := by
    rw [sum_sub_distrib,sum_const,card_univ,ZMod.card,nsmul_eq_mul,mean]
    field_simp
    ring
  simpa only [sub_sub_sub_cancel_right] using cycle_gap h (fun i => x i - mean x) hh

theorem center_lies (x : ZMod N → ℝ) {a b : ℝ}
    (hx : ∀ i, a ≤ x i ∧ x i ≤ b) :
    a ≤ mean x ∧ mean x ≤ b := by
  have hn : 0 < (N:ℝ) := by exact_mod_cast NeZero.pos _
  rw [mean,le_div_iff₀ hn,div_le_iff₀ hn,mul_comm a,mul_comm b]
  have ha := sum_le_sum (s:=univ) fun i _ => (hx i).1
  have hb := sum_le_sum (s:=univ) fun i _ => (hx i).2
  simpa only [sum_const,card_univ,ZMod.card,nsmul_eq_mul] using And.intro ha hb

end QXY.Rings
