module

public import QXY.MixedLayer
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Order of choices in the dense regime. The filling is fixed before the volume and inverse temperature. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Bose

open QXY.Ray Filter Topology

def Ample (p : Settings) :=
  8*((p.K:ℝ)+1)*p.ξ+p.ξ ≤ tiny ∧ Real.exp (100000000000*p.t - (p.K:ℝ)/2) < tiny

theorem choose_slabs : ∃ p, Ample p := by
  have hs := soft_pos
  let t := 96 / softness^2
  have ht : 0 < t := by unfold t; positivity
  have hb : 96 ≤ softness^2*t := (mul_div_cancel₀ 96 (by positivity : softness^2 ≠ 0)).ge
  obtain ⟨K,hK⟩ := exists_nat_gt (2*(100000000000*t-Real.log tiny))
  have hg' : Real.exp (100000000000*t - (K:ℝ)/2) < tiny :=
    (Real.lt_log_iff_exp_lt tiny_pos).mp (by linarith)
  have hg : Real.exp (24*t - (K:ℝ)/2) < tiny :=
    (Real.lt_log_iff_exp_lt tiny_pos).mp (by linarith)
  have hp := tiny_pos
  let ξ := tiny/(8*((K:ℝ)+1)+1)
  have hx : 0 < ξ := by unfold ξ; positivity
  have hg₁ : (8*((K:ℝ)+1)+1)*ξ = tiny :=
    mul_div_cancel₀ tiny (by positivity)
  have hc : 8*((K:ℝ)+1)*ξ ≤ tiny := by linarith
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
  refine ⟨⟨t,K,ξ,ε,T,ht,hb,hg,hx,hd,hc,hh,hl,hw,hT⟩,?_,hg'⟩
  change 8*((K:ℝ)+1)*ξ+ξ ≤ tiny
  linarith


def rangeSize (p : Settings) := 32 * ((p.T:ℝ)+1)
def fraction (p : Settings) := p.ξ / (64+16*p.t*rangeSize p)

variable {m ν : ℕ} {p : Settings}

theorem range_pos (p : Settings) : 0 < rangeSize p := by unfold rangeSize; positivity

theorem fraction_pos (p : Settings) : 0 < fraction p := by
  have := range_pos p
  have := p.positive
  exact div_pos p.xi (by positivity)

theorem fraction_le (p : Settings) : 64*fraction p + 16*p.t*fraction p*rangeSize p ≤ p.ξ := by
  have := range_pos p
  have := p.positive
  have he : (64+16*p.t*rangeSize p)*fraction p = p.ξ := mul_div_cancel₀ p.ξ (by positivity)
  linarith

theorem narrow (p : Settings) : 64*fraction p ≤ p.ξ := by
  have := range_pos p
  have := p.positive
  have := fraction_pos p
  linarith [fraction_le p,show 0 < 16*p.t*fraction p*rangeSize p by positivity]

def margin (p : Settings) (ν : ℕ) := fraction p * ν

structure Stable (p : Settings) (ν : ℕ) : Prop where
  ample : Ample p
  size : 10000000000 ≤ ν
  time : p.t ≤ ν
  band : 32*rangeSize p ≤ margin p ν
  bill : 8*(p.K:ℝ) ≤ p.t * fraction p^2 * ν

theorem stable_eventually (hp : Ample p) : ∀ᶠ ν in atTop, Stable p ν := by
  have ht := p.positive
  have hd := fraction_pos p
  have he : Tendsto (fun ν : ℕ => (ν:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 10000000000,he.eventually (eventually_ge_atTop p.t),
    he.eventually (eventually_ge_atTop (32*rangeSize p/fraction p)),
    he.eventually (eventually_ge_atTop (8*(p.K:ℝ)/(p.t*fraction p^2)))] with ν hν h₁ h₂ h₃
  exact ⟨hp,hν,h₁,(div_le_iff₀' hd).mp h₂,(div_le_iff₀' (by positivity)).mp h₃⟩

theorem Stable.pos (h : Stable p ν) : 0 < (ν:ℝ) := p.positive.trans_le h.time
theorem Stable.time_pos (h : Stable p ν) : 0 < duration ν p.t := mul_pos p.positive (inv_pos.mpr h.pos)
theorem Stable.time_le (h : Stable p ν) : duration ν p.t ≤ 1 := by
  rw [duration,← div_eq_mul_inv]
  exact (div_le_one h.pos).mpr h.time

theorem Stable.band_small (h : Stable p ν) : 64*margin p ν ≤ p.ξ*ν := by
  rw [margin,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (narrow p) h.pos.le

theorem Stable.thin (h : Stable p ν) : 64*margin p ν ≤ ν :=
  h.band_small.trans (mul_le_of_le_one_left h.pos.le p.xi_le)

end QXY.Bose
