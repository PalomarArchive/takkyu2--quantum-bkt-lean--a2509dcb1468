module

public import QXY.Across
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! From equilibrium stiffness to a long-distance equal-time correlation bound. -/

@[expose] public section
noncomputable section

open Classical Matrix Finset

namespace QXY

variable {m n a : ℕ} {J β c r s M : ℝ}

def Far (m n : ℕ) (c : ℝ) (a : ℕ) (M : ℝ) :=
  ∀ x : Site n, a ≤ R x → equalCorr m c 0 x ≤ M

theorem Far.time (h : Far m n c a M) (hr : 0 ≤ r) (hs : 0 ≤ s) (ht : r+s = c)
    (x y : Site n) (hd : a ≤ R (y-x)) : corr m r s x y ≤ timeCost m c * M := by
  refine (time_le_equal hr hs m x y).trans ?_
  rw [ht,equal_difference m c x y]
  exact mul_le_mul_of_nonneg_left (h _ hd) (timeCost_pos ..).le

theorem line_bound (hc : 0 ≤ c) (A : Op m n) (k : ℕ) (hm : 0 ≤ M)
    (h : ∀ e : Bond n, gateLine k e ≠ 0 → |timeTrace r s A (current m (tip e) e.1)| ≤ M) :
    |timeTrace r s A (force m c (gateLine k))| ≤ c * side n * M := by
  refine (force_bound hc A (gateLine k) (line_weight _) h).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by exact_mod_cast line_size n k) hc) hm

theorem separated_bound (hc : 0 ≤ c) (h : Far m n c (across n) M) :
    |response c (force m c (gateLine (side n-1))) (force (n := n) m c (gateLine (across n)))| ≤
      (c * side n * (timeCost m c * M))^2 * part m n c := by
  apply response_bound hc
  intro r s hr hs ht
  let K := (timeCost m c * M)^2 * part m n c
  have hk : 0 ≤ K := mul_nonneg (sq_nonneg _) (part_pos ..).le
  rw [time_cycle]
  refine le_trans (b := c * side n * (c * side n * K)) ?_ (by unfold K; ring_nf; exact le_rfl)
  refine line_bound hc _ _ (mul_nonneg (mul_nonneg hc (Nat.cast_nonneg _)) hk) ?_
  intro e he
  rw [time_cycle]
  apply line_bound hc _ _ hk
  intro f hf
  have hg := line_gap he hf
  have hb := h.time hr hs ht
  unfold K
  rw [← ht]
  subst c
  exact two_currents hr hs (tip_ne e) (tip_ne f)
    (hb _ _ (hg _ _ (.inr rfl) (.inr rfl))) (hb _ _ (hg _ _ (.inr rfl) (.inl rfl)))
    (hb _ _ (hg _ _ (.inl rfl) (.inr rfl))) (hb _ _ (hg _ _ (.inl rfl) (.inl rfl)))

theorem helicity_far (hc : 0 ≤ β*J) (h : Far m n (β*J) (across n) M) :
    U m n J β false ≤ (β*J * side n * (timeCost m (β*J) * M))^2 := by
  have he := ((response_U hc (across_lt n) m).trans (le_abs_self _)).trans
    (separated_bound hc h)
  have hz : Z m n J β = part m n (β*J) := by rw [Z,heat_eq]; rfl
  rw [hz] at he
  exact le_of_mul_le_mul_right he (part_pos ..)

theorem far_floor (hc : 0 ≤ β*J) (hu : 2/25 ≤ U m n J β false)
    (hm : 0 ≤ M) (h : Far m n (β*J) (across n) M) :
    1/4 ≤ β*J * timeCost m (β*J) * side n * M := by
  have ht := timeCost_pos m (β*J)
  have hh := hu.trans (helicity_far hc h)
  exact le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by positivity) (by linarith only [hh])

end QXY
