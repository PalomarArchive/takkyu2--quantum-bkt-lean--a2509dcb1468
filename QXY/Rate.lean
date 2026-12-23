module

public import QXY.Mass
public import QXY.MomentBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Passage from finite-size exponential bounds to exact even-volume logarithmic rates. -/

@[expose] public section
noncomputable section

open Classical Filter Topology

namespace QXY

variable {m : ℕ} {J β μ : ℝ} {i : Bool}

theorem pure_rate {r s C : ℝ} (h : r < s) :
    ∀ᶠ n in atTop, C * (side n:ℝ)^2 * Real.exp (-s * side n) < Real.exp (-r * side n) := by
  have ht := geometric_zero (Real.exp (r-s)) (Real.exp_pos _).le
    (Real.exp_lt_one_iff.mpr (by linarith)) C
  filter_upwards [ht.eventually (gt_mem_nhds zero_lt_one)] with n hn
  rw [← div_lt_one (Real.exp_pos _), mul_div_assoc, ← Real.exp_sub,
    show -s * (side n:ℝ) - -r * side n = (side n:ℝ) * (r-s) by ring, Real.exp_nat_mul]
  exact hn

theorem rate_sandwich (f : ℕ → ℝ)
    (hl : ∀ k, alpha * Real.exp (-μ * side (2*k)) ≤ f (2*k))
    (hu : ∀ r : ℝ, r < μ → ∃ s C : ℝ, r < s ∧
      ∀ n : ℕ, f n ≤ C * (side n:ℝ)^2 * Real.exp (-s * side n)) :
    rateLimit f μ := by
  have hp (k : ℕ) := lt_of_lt_of_le (mul_pos alpha_pos (Real.exp_pos _)) (hl k)
  apply tendsto_order.mpr
  constructor
  · intro r hr
    obtain ⟨s,C,hs,hc⟩ := hu r hr
    filter_upwards [even_top.eventually (pure_rate (C := C) hs)] with k hk
    rw [lt_div_iff₀ (side_pos _), lt_neg, ← neg_mul, Real.log_lt_iff_lt_exp (hp k)]
    exact (hc (2*k)).trans_lt hk
  intro r hr
  have ht : Tendsto (fun k : ℕ => μ - Real.log alpha / side (2*k)) atTop (𝓝 μ) := by
    simpa using (tendsto_const_nhds (x := μ)).sub
      (even_size_top.const_div_atTop (Real.log alpha))
  filter_upwards [ht.eventually (gt_mem_nhds hr)] with k hk
  have h := Real.log_le_log (mul_pos alpha_pos (Real.exp_pos _)) (hl k)
  rw [Real.log_mul alpha_pos.ne' (Real.exp_pos _).ne',Real.log_exp] at h
  refine lt_of_le_of_lt ?_ hk
  rw [div_le_iff₀ (side_pos _), sub_mul, div_mul_cancel₀ _ (side_pos _).ne']
  linarith

theorem both_rates (hJ : 0 < J) (hβ : 0 < β)
    (h : ∀ r : ℝ, 0 < r → r < mass m J β i → exponential m J β i r) :
    rateLimit (fun n => D m n J β i) (mass m J β i) ∧
    rateLimit (fun n => U m n J β i) (mass m J β i) := by
  have hu (r : ℝ) (hr : r < mass m J β i) :
      ∃ s C : ℝ, r < s ∧ ∀ n : ℕ, U m n J β i ≤ C * (side n:ℝ)^2 * Real.exp (-s * side n) := by
    by_cases hn : r < 0
    · refine ⟨0,8 * tiltCost m J β,hn, fun n => ?_⟩
      rw [neg_zero, zero_mul, Real.exp_zero, mul_one]
      have he : 1 ≤ (side n:ℝ) := by exact_mod_cast (by unfold side; omega : 1 ≤ side n)
      exact (U_uniform hJ.le hβ.le m n i).trans
        (le_mul_of_one_le_right (mul_nonneg (by norm_num) (tiltCost_pos ..).le) (by nlinarith))
    obtain ⟨s,hs,hs'⟩ := exists_between hr
    obtain ⟨C,_,hc⟩ := h s (lt_of_le_of_lt (le_of_not_gt hn) hs) hs'
    exact ⟨s,C,hs,fun n => (hc n).2⟩
  have hd := D_le_U hJ.le hβ.le m
  refine ⟨rate_sandwich _ (mass_floor hJ hβ m · i) ?_,
    rate_sandwich _ (fun k => (mass_floor hJ hβ m k i).trans (hd _ i)) hu⟩
  intro r hr
  obtain ⟨s,C,hs,hc⟩ := hu r hr
  exact ⟨s,C,hs,fun n => (hd n i).trans (hc n)⟩

theorem zero_rates (hJ : 0 < J) (hβ : 0 < β) (h : mass m J β i = 0) :
    rateLimit (fun n => D m n J β i) 0 ∧ rateLimit (fun n => U m n J β i) 0 := by
  simpa only [h] using both_rates (m := m) (i := i) hJ hβ (fun _ hr hs => by linarith)

theorem vanishing_of_exponential {r : ℝ} (hJ : 0 < J) (hβ : 0 < β) (hr : 0 < r)
    (he : exponential m J β i r) : Tendsto (fun n => U m n J β i) atTop (𝓝 0) := by
  obtain ⟨C,_,hc⟩ := he
  have ht := geometric_zero (Real.exp (-r)) (Real.exp_pos _).le
    (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hr)) C
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun n => U_nonneg hJ.le hβ.le m n i) (fun n => ?_)
  rw [← Real.exp_nat_mul, mul_comm (side n:ℝ) (-r)]
  exact (hc n).2

end QXY
