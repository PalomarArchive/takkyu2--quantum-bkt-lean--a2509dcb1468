module

public import QXY.GaugeBose
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Uniform algebraic upper bound at every positive temperature and vanishing condensate density. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Bose

open Filter Topology

variable {n ν : ℕ} {β : ℝ}

def eta (ν : ℕ) (β : ℝ) := 1/(64*(1+β*(16*scale ν β)))
def amplitude (ν : ℕ) (β : ℝ) := β⁻¹ * Real.exp (β*(16*scale ν β))
def meanG (n ν : ℕ) (β : ℝ) := (∑ x : Site n, green ν β x) / (side n : ℝ)^2

theorem eta_pos (ν : ℕ) (hb : 0 < β) : 0 < eta ν β := by
  have := scale_pos ν β
  unfold eta
  positivity

theorem amplitude_pos (ν : ℕ) (hb : 0 < β) : 0 < amplitude ν β := by
  unfold amplitude
  positivity

theorem power_upper (ν : ℕ) (hb : 0 < β) (x : Site n) :
    green ν β x ≤ amplitude ν β * (1 + (R x:ℝ)) ^ (-eta ν β) := by
  let t := 4*eta ν β
  have he := eta_pos ν hb
  have hp := scale_pos ν β
  have ha : 0 ≤ β * (16*scale ν β) := by positivity
  have ht : 0 ≤ t := by unfold t; positivity
  have ht' : t ≤ 1 := by
    unfold t eta
    field_simp
    linarith
  have hcost : 8*(β*(16*scale ν β))*t ≤ 1/2 := by
    unfold t eta
    field_simp
    linarith
  apply le_of_tendsto (green_limit ν hb x)
  filter_upwards [eventually_ge_atTop ν] with m hm
  refine (gauge_bound (by omega : ν ≤ m+1) hb x _ (shell_bound (R x) ht ht')).trans ?_
  rw [shell_height,amplitude,Real.rpow_def_of_pos (by positivity),mul_assoc β⁻¹,← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hb.le)
  apply Real.exp_le_exp.mpr
  have hE := mul_le_mul_of_nonneg_left (shell_energy n (R x) t) ha
  have h₁ := mul_le_mul_of_nonneg_right hcost (mul_nonneg ht (harmonic_nonneg (R x)))
  have h₂ := mul_le_mul_of_nonneg_left (harmonic_log (R x)) he.le
  unfold t at hE h₁ ⊢
  linarith only [hE,h₁,h₂]

theorem green_cap (ν : ℕ) (hb : 0 < β) (x : Site n) :
    green ν β x ≤ amplitude ν β := by
  exact (power_upper ν hb x).trans (mul_le_of_le_one_right (amplitude_pos ν hb).le
    (Real.rpow_le_one_of_one_le_of_nonpos (le_add_of_nonneg_right (Nat.cast_nonneg _))
      (neg_nonpos.mpr (eta_pos ν hb).le)))

theorem average_nonneg (ν : ℕ) (hb₀ : 0 < β) (n : ℕ) : 0 ≤ meanG n ν β :=
  div_nonneg (sum_nonneg (fun x _ => green_nn ν hb₀ x)) (sq_nonneg _)

theorem average_upper (ν : ℕ) (hb₀ : 0 < β) (n k : ℕ) :
    meanG n ν β ≤ (2 * (k : ℝ) + 1)^2 * amplitude ν β / (side n : ℝ)^2 +
      amplitude ν β * (1 + (k : ℝ)) ^ (-eta ν β) := by
  let b := amplitude ν β * (1 + (k : ℝ)) ^ (-eta ν β)
  have hb : 0 ≤ b := mul_nonneg (amplitude_pos ν hb₀).le (Real.rpow_nonneg (by positivity) _)
  have bound (x : Site n) :
      green ν β x ≤ (if x ∈ ball n k then amplitude ν β else 0) + b := by
    split
    · exact (green_cap ν hb₀ x).trans (le_add_of_nonneg_right hb)
    · next e =>
      have hk : k ≤ R x := by
        simp [ball] at e
        exact e.le
      rw [zero_add]
      refine (power_upper ν hb₀ x).trans (mul_le_mul_of_nonneg_left ?_ (amplitude_pos ν hb₀).le)
      exact Real.rpow_le_rpow_of_nonpos (by positivity) (by gcongr) (neg_nonpos.mpr
        (eta_pos ν hb₀).le)
  have hp := side_pos n
  rw [meanG, div_le_iff₀ (by positivity), add_mul, div_mul_cancel₀ _ (by positivity)]
  refine (sum_le_sum (fun x _ => bound x)).trans ?_
  rw [sum_add_distrib, ← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, sum_const,
    nsmul_eq_mul, nsmul_eq_mul, card_univ, card_site, Nat.cast_pow, mul_comm _ b]
  exact add_le_add_left (mul_le_mul_of_nonneg_right (by exact_mod_cast ball_card n k)
    (amplitude_pos ν hb₀).le) _

theorem no_condensation (ν : ℕ) (hb₀ : 0 < β) :
    Tendsto (fun n => meanG n ν β) atTop (𝓝 0) := by
  apply tendsto_order.mpr
  refine ⟨fun a ha => Eventually.of_forall (fun n => ha.trans_le (average_nonneg ν hb₀ n)), ?_⟩
  intro a ha
  have htop : Tendsto (fun k : ℕ => 1 + (k : ℝ)) atTop atTop := by
    simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one, add_comm] using
      (tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1)
  have he := ((tendsto_rpow_neg_atTop (eta_pos ν hb₀)).comp htop).const_mul (amplitude ν β)
  rw [mul_zero] at he
  obtain ⟨k,hk⟩ := (he.eventually (gt_mem_nhds (half_pos ha))).exists
  have hn := ((tendsto_pow_atTop (α := ℝ) (by decide : 2 ≠ 0)).comp side_top).const_div_atTop
    ((2 * (k : ℝ) + 1)^2 * amplitude ν β)
  filter_upwards [hn.eventually (gt_mem_nhds (half_pos ha))] with n h
  exact (average_upper ν hb₀ n k).trans_lt ((add_lt_add h hk).trans_eq (add_halves _))

end QXY.Bose
