module

public import QXY.ScreenCount
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A lower bound for every integer current even when both endpoints use their most restrictive tests. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Mosaic

open QXY.Ray QXY.Pulse Real

variable {a b c d k l n i j r s : ℕ} {x y z t h u v q : ℝ}
open QXY.Mark
variable {I : Type} [Fintype I] {p l₀ b₀ : ℕ} {w : Slot d} {u₀ : Event I}
open QXY.Rough
variable {j₀ : ℤ} {z₀ : Duo d}

theorem settle_term (d : ℕ) (hk : k ≤ cut j) :
    portionCap j * catalog.term j k ≤ settled d (j+k,k) := by
  have hh : j+k+k ≤ 26 ∨ k = 0 := by unfold cut at hk; omega
  have he : compatible (j+k) k := by unfold compatible; omega
  have ht : catalog.term j k = weighted (j+k)*weighted k := by
    rw [Sheet.term,clock_rate]; rfl
  simp only [settled,twinFee,fixedFee,bit_true he,one_mul,ht,afterTime]
  have hn := (weighted_pos (j+k)).le
  have hn' := (weighted_pos k).le
  rcases le_or_gt j 26 with hj|hj
  · have hl : j+k+k ≤ 26 := by omega
    rw [cap_eq hj,Nat.sub_eq_zero_of_le hl,exposure_zero]
    linarith only [mul_le_mul_of_nonneg_right (time_pair d hl) (mul_nonneg hn hn')]
  have hv : k = 0 := by omega
  subst k
  rw [portionCap,free_mass d (show 0 ≤ 16 by decide)]
  simp only [Nat.add_zero] at *
  linarith only [mul_le_mul_of_nonneg_right (visible d j)
    (mul_nonneg (mul_nonneg hn hn') (mul_nonneg (exposure_pos (j-26)).le (exposure_pos (j-26)).le))]

theorem baseline (d : ℕ) (j : ℤ) :
    basis j ≤ slice netCount (screenLaw (d:=d)) j := by
  have hp := (settled_push d).trans (screen_weight d) (to_slice current (settled_weight d))
  have hg : slice netCount (screenLaw (d:=d)) j = slice current (settled d) j := (hp j).tsum_eq
  rw [hg,basis_abs]
  have hs := slice_series (to_slice current (settled_weight d)) (settled_comm d) j
  refine (full_cap _).trans ?_
  rw [Sheet.prefixSum,mul_sum,← hs.tsum_eq]
  refine (sum_le_sum (s:=range (cut j.natAbs+1)) fun k hk =>
    settle_term d (Nat.le_of_lt_succ (mem_range.mp hk))).trans ?_
  exact hs.summable.sum_le_tsum _ (fun _ _ => (settled_weight d).nn _)

end QXY.Mosaic
