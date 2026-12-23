module

public import QXY.ColdGreen
public import QXY.ColdStiff
public import QXY.HighBose
public import QXY.PowerBose
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Simple public constants valid for the two temperature regions at one fixed interaction. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Bose

open QXY.Ray QXY.Dipole Filter Topology

variable {n ν : ℕ} {p : Settings} {β : ℝ}

theorem hot_explicit (ν : ℕ) (hb : 0 < β)
    (he : β ≤ 1/(1024*(100000000+(ν:ℝ)))) : Hot ν β := by
  have ht : β * (1024 * (100000000 + ν)) ≤ 1 := (le_div_iff₀ (by positivity)).mp he
  have hs : Real.sqrt β ≤ 1/1024 := Real.sqrt_le_iff.mpr ⟨by norm_num,by
    linarith [mul_nonneg hb.le (Nat.cast_nonneg (α:=ℝ) ν)]⟩
  have hr : β*(1/Real.sqrt β) = Real.sqrt β := by
    rw [mul_one_div,div_eq_iff (Real.sqrt_pos.2 hb).ne',← sq,Real.sq_sqrt hb.le]
  unfold Hot scale
  linarith

theorem price_lb {b : ℝ} (hc : b ≤ 192) : 9/5 ≤ reward b := by
  unfold reward
  have hh : softness ≤ 1/1000000 := div_le_div_of_nonneg_right rare_small (by norm_num)
  linarith [mul_le_mul_of_nonneg_left hc soft_pos.le,
    Real.add_one_le_exp (-softness*(2*b+8))]

theorem low_green (h : Stable p ν) (hb : 1 ≤ β) (x : Site n) :
    ((ν:ℝ)/9) * (1+(R x:ℝ)) ^ (-(1/2048):ℝ) ≤ green ν β x := by
  refine le_trans ?_ (cold_green h hb x)
  have he : coldExponent ≤ 1/2048 := by unfold coldExponent softness; linarith [rare_small]
  refine mul_le_mul ?_
    (Real.rpow_le_rpow_of_exponent_le (le_add_of_nonneg_right (Nat.cast_nonneg _))
      (neg_le_neg he)) (Real.rpow_nonneg (by positivity) _) (coldG_pos h).le
  unfold coldG
  linarith [mul_le_mul_of_nonneg_left (price_lb (b:=192) le_rfl)
    (Nat.cast_nonneg (α:=ℝ) ν),Nat.cast_nonneg (α:=ℝ) ν]

theorem low_modulus (h : Stable p ν) (hb : 1 ≤ β) (n : ℕ) (i : Bool) :
    3/10 ≤ modulus n ν β i :=
  le_trans (by unfold coldU; linarith [price_lb (b:=8) (by norm_num)])
    (cold_modulus h hb n i)

theorem cold_eventually :
    ∃ ν₀ : ℕ, 0 < ν₀ ∧ ∀ ν ≥ ν₀, ∃ p, Stable p ν := by
  obtain ⟨p,hp⟩ := choose_slabs
  obtain ⟨k,hk⟩ := eventually_atTop.1 (stable_eventually hp)
  exact ⟨k,by have := (hk k le_rfl).size; omega,fun _ h => ⟨p,hk _ h⟩⟩

end QXY.Bose
