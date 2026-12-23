module

public import QXY.Amplitude
public import QXY.Wide
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Order of choices for the short time layer. The spin is chosen last. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Ray

def tiny := (rare/4)^2

theorem tiny_pos : 0 < tiny := by unfold tiny; have := rare_pos; positivity

theorem tiny_le : tiny ≤ 1 := by
  unfold tiny
  nlinarith [rare_pos,rare_small]

structure Settings where
  t : ℝ
  K : ℕ
  ξ : ℝ
  ε : ℝ
  T : ℕ
  positive : 0 < t
  broad : 96 ≤ softness^2*t
  tail : Real.exp (24*t - (K:ℝ)/2) < tiny
  xi : 0 < ξ
  xi_le : ξ ≤ 1
  cost : 8*((K:ℝ)+1)*ξ ≤ tiny
  weak : 16*ε ≤ softness
  low : ε*(K:ℝ)^2 ≤ ξ
  covered : Covered ε T
  order : K ≤ T

theorem settings_exist : Nonempty Settings := by
  have hs := soft_pos
  let t := 96 / softness^2
  have ht : 0 < t := by unfold t; positivity
  have hb : 96 ≤ softness^2*t := (mul_div_cancel₀ 96 (by positivity : softness^2 ≠ 0)).ge
  obtain ⟨K,hK⟩ := exists_nat_gt (2*(24*t-Real.log tiny))
  have hg : Real.exp (24*t - (K:ℝ)/2) < tiny :=
    (Real.lt_log_iff_exp_lt tiny_pos).mp (by linarith)
  have hp := tiny_pos
  let ξ := tiny/(8*((K:ℝ)+1))
  have hx : 0 < ξ := by unfold ξ; positivity
  have hc : 8*((K:ℝ)+1)*ξ ≤ tiny :=
    (mul_div_cancel₀ tiny (by positivity : 8*((K:ℝ)+1) ≠ 0)).le
  have hd : ξ ≤ 1 := by
    nlinarith [tiny_le,mul_nonneg (Nat.cast_nonneg (α := ℝ) K) hx.le]
  let ε := min (softness/16) (ξ/((K:ℝ)^2+1))
  have he : 0 < ε := by unfold ε; positivity
  have hh : 16*ε ≤ softness := by
    have : ε ≤ softness/16 := min_le_left ..
    linarith
  have hl : ε*(K:ℝ)^2 ≤ ξ := by
    have : ε ≤ ξ/((K:ℝ)^2+1) := min_le_right ..
    linarith [(le_div_iff₀ (by positivity)).mp this]
  obtain ⟨T,hT,hw⟩ := choose_cover he K
  exact ⟨⟨t,K,ξ,ε,T,ht,hb,hg,hx,hd,hc,hh,hl,hw,hT⟩⟩

variable (p : Settings)

def Large (m : ℕ) := 1024 * ((p.T:ℝ)+1) ≤ p.ξ * cap m

theorem large_eventual : ∃ M : ℕ, ∀ m ≥ M, Large p m := by
  obtain ⟨M,hM⟩ := exists_nat_gt (2048*((p.T:ℝ)+1)/p.ξ)
  refine ⟨M,fun m hm => ?_⟩
  have ht : 2048*((p.T:ℝ)+1) < (m:ℝ)*p.ξ :=
    (div_lt_iff₀ p.xi).mp (hM.trans_le (by exact_mod_cast hm))
  unfold Large cap spin
  nlinarith [p.xi]

theorem Settings.wide {v w : ℝ} (hv : 1/4 ≤ v) (hw : 1/4 ≤ w) :
    Wide (p.t*v*w) p.ε := by
  have := p.positive
  have hv' : 0 < v := by linarith
  have hw' : 0 < w := by linarith
  refine ⟨by positivity,p.covered.1,p.weak,?_⟩
  have hl : (1:ℝ)/16 ≤ v*w := by nlinarith
  have := mul_le_mul_of_nonneg_left hl (show 0 ≤ softness^2*p.t by positivity)
  linarith [p.broad]

end QXY.Ray
