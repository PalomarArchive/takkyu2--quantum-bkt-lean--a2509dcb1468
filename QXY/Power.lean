module

public import QXY.Radial
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! Algebraic upper bounds and absence of condensation at every fixed finite temperature. -/

@[expose] public section
noncomputable section

open Classical Filter Topology Finset

namespace QXY

variable {m n : ℕ} {J β : ℝ}

def exponent (m : ℕ) (J β : ℝ) : ℝ := 1 / (64 * (1 + β * J * cap m ^ 2))

theorem exponent_pos (hJ : 0 ≤ J) (hβ : 0 ≤ β) (m : ℕ) : 0 < exponent m J β := by
  unfold exponent
  positivity

theorem exponent_cost (hJ : 0 ≤ J) (hβ : 0 ≤ β) (m : ℕ) :
    8 * (β * J * cap m ^ 2) * (4 * exponent m J β) ≤ 1 / 2 := by
  unfold exponent
  field_simp
  linarith

theorem power_upper (hJ : 0 ≤ J) (hβ : 0 ≤ β) (m : ℕ) (x : Site n) :
    G m J β x ≤ cap m ^ 2 * (1 + (R x : ℝ)) ^ (-exponent m J β) := by
  let t := 4 * exponent m J β
  have he := exponent_pos hJ hβ m
  have ht : 0 ≤ t := by unfold t; positivity
  have ht' : t ≤ 1 := by
    have ha : 0 ≤ β * J * cap m ^ 2 := by positivity
    unfold t exponent
    field_simp
    linarith
  refine (gauge_upper hJ hβ m x _ (shell_bound (R x) ht ht')).trans ?_
  rw [shell_height, Real.rpow_def_of_pos (by positivity)]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  apply Real.exp_le_exp.mpr
  have hcost : 8 * (β * J * cap m ^ 2) * t ≤ 1 / 2 := exponent_cost hJ hβ m
  have hE := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (shell_energy n (R x) t) (mul_nonneg hβ hJ)) (sq_nonneg (cap m))
  have h₁ := mul_le_mul_of_nonneg_right hcost (mul_nonneg ht (harmonic_nonneg (R x)))
  have h₂ := mul_le_mul_of_nonneg_left (harmonic_log (R x)) he.le
  refine (sub_le_sub hE (le_refl (t * harmonicSum (R x)))).trans ?_
  unfold t at h₁ ⊢
  linarith only [h₁, h₂]

def graphRadius (x : Site n) := rad x.1 + rad x.2

theorem graph_upper (hJ : 0 ≤ J) (hβ : 0 ≤ β) (m : ℕ) (x : Site n) :
    G m J β x ≤ cap m ^ 2 * (1 + (graphRadius x : ℝ)) ^ (-(exponent m J β / 2)) := by
  have hd : (graphRadius x : ℝ) ≤ 2 * R x := by
    exact_mod_cast (show graphRadius x ≤ 2 * R x by unfold graphRadius R; omega)
  have h₁ : 1 + (graphRadius x : ℝ) ≤ (1 + (R x : ℝ))^2 := by nlinarith [sq_nonneg (R x : ℝ)]
  have h₂ := Real.log_le_log (by positivity) h₁
  rw [Real.log_pow, Nat.cast_ofNat] at h₂
  refine (power_upper hJ hβ m x).trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
  rw [Real.rpow_def_of_pos (by positivity), Real.rpow_def_of_pos (by positivity)]
  exact Real.exp_le_exp.mpr (by linarith [mul_le_mul_of_nonneg_right h₂ (exponent_pos hJ hβ m).le])

theorem average_nonneg (hJ : 0 ≤ J) (hβ : 0 ≤ β) (m n : ℕ) : 0 ≤ average m n J β :=
  div_nonneg (sum_nonneg (fun x _ => G_nonneg hJ hβ m x)) (sq_nonneg _)

theorem side_pos (n : ℕ) : 0 < (side n : ℝ) := by unfold side; positivity

theorem average_upper (hJ : 0 ≤ J) (hβ : 0 ≤ β) (m n k : ℕ) :
    average m n J β ≤ (2 * (k : ℝ) + 1)^2 * cap m ^ 2 / (side n : ℝ)^2 +
      cap m ^ 2 * (1 + (k : ℝ)) ^ (-exponent m J β) := by
  let b := cap m ^ 2 * (1 + (k : ℝ)) ^ (-exponent m J β)
  have hb : 0 ≤ b := mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (by positivity) _)
  have bound (x : Site n) :
      G m J β x ≤ (if x ∈ ball n k then cap m ^ 2 else 0) + b := by
    split
    · exact (G_cap hJ hβ m x).trans (le_add_of_nonneg_right hb)
    · next e =>
      have hk : k ≤ R x := by
        simp [ball] at e
        exact e.le
      rw [zero_add]
      refine (power_upper hJ hβ m x).trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
      exact Real.rpow_le_rpow_of_nonpos (by positivity) (by gcongr) (neg_nonpos.mpr
        (exponent_pos hJ hβ m).le)
  have hp := side_pos n
  rw [average, div_le_iff₀ (by positivity), add_mul, div_mul_cancel₀ _ (by positivity)]
  refine (sum_le_sum (fun x _ => bound x)).trans ?_
  rw [sum_add_distrib, ← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, sum_const,
    nsmul_eq_mul, nsmul_eq_mul, card_univ, card_site, Nat.cast_pow, mul_comm _ b]
  exact add_le_add_left (mul_le_mul_of_nonneg_right (by exact_mod_cast ball_card n k)
    (sq_nonneg _)) _

theorem side_top : Tendsto (fun n => (side n : ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 4)

theorem no_condensation (hJ : 0 ≤ J) (hβ : 0 ≤ β) (m : ℕ) :
    Tendsto (fun n => average m n J β) atTop (𝓝 0) := by
  apply tendsto_order.mpr
  refine ⟨fun a ha => Eventually.of_forall (fun n => ha.trans_le (average_nonneg hJ hβ m n)), ?_⟩
  intro a ha
  have htop : Tendsto (fun k : ℕ => 1 + (k : ℝ)) atTop atTop := by
    simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one, add_comm] using
      (tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1)
  have he := ((tendsto_rpow_neg_atTop (exponent_pos hJ hβ m)).comp htop).const_mul (cap m ^ 2)
  rw [mul_zero] at he
  obtain ⟨k,hk⟩ := (he.eventually (gt_mem_nhds (half_pos ha))).exists
  have hn := ((tendsto_pow_atTop (α := ℝ) (by decide : 2 ≠ 0)).comp side_top).const_div_atTop
    ((2 * (k : ℝ) + 1)^2 * cap m ^ 2)
  filter_upwards [hn.eventually (gt_mem_nhds (half_pos ha))] with n h
  exact (average_upper hJ hβ m n k).trans_lt ((add_lt_add h hk).trans_eq (add_halves _))

end QXY
