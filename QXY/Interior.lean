module

public import QXY.Settings
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A positive constant lower amplitude throughout the short layer. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Ray

variable {m : ℕ} {v w : ℝ} {p : Settings}

def Central (m : ℕ) (v : ℝ) := |v-cap m| ≤ 3/4 * cap m

def baseAmp (p : Settings) (m : ℕ) (v : ℝ) := max (1/4) (amp m v - p.ξ/8)

theorem base_lower (p : Settings) (m : ℕ) (v : ℝ) : 1/4 ≤ baseAmp p m v := le_max_left ..

theorem base_nn (p : Settings) (m : ℕ) (v : ℝ) : 0 ≤ baseAmp p m v :=
  le_trans (by norm_num) (base_lower ..)

theorem base_le (p : Settings) (m : ℕ) (v : ℝ) : baseAmp p m v ≤ 1 :=
  max_le (by norm_num) (by linarith [amp_le m v,p.xi])

theorem amp_sq (h : |v-cap m| ≤ cap m) :
    (amp m v * cap m)^2 = (cap m)^2 - (v-cap m)^2 := by
  have ht : (v-cap m)^2 ≤ (cap m)^2 := sq_le_sq.mpr (h.trans (le_abs_self _))
  rw [amp,div_mul_cancel₀ _ (cap_pos _).ne',Real.sq_sqrt (by nlinarith)]
  ring

theorem central_amp (h : Central m v) : 1/2 ≤ amp m v := by
  have hp := cap_pos m
  have he : (v-cap m)^2 ≤ (3/4 * cap m)^2 := sq_le_sq.mpr (h.trans (le_abs_self _))
  have hq := amp_sq (m := m) (v := v) (h.trans (by linarith))
  apply le_of_mul_le_mul_right _ hp
  apply le_of_sq_le_sq _ (mul_nonneg (amp_nn ..) hp.le)
  nlinarith

theorem amp_diff (h : Central m v) (hl : Large p m)
    (hd : |w-v| ≤ 16*((p.T:ℝ)+1)) :
    |amp m w - amp m v| ≤ p.ξ / 8 := by
  have hc := cap_pos m
  have hp := p.xi
  have hx : |w-v| ≤ p.ξ * cap m / 64 := by unfold Large at hl; linarith
  have hy : |w-v| ≤ cap m / 64 := hx.trans (by nlinarith [p.xi_le])
  have hv : |v-cap m| ≤ cap m := h.trans (by linarith)
  have hw : |w-cap m| ≤ cap m := (abs_sub_le w v (cap m)).trans (by unfold Central at h; linarith)
  have hb : |(w-cap m)+(v-cap m)| ≤ 2*cap m :=
    (abs_add_le ..).trans (by linarith)
  have hg : |amp m w-amp m v| * ((amp m w+amp m v)*cap m^2) ≤
      p.ξ*cap m/64 * (2*cap m) := by
    have he : (amp m w-amp m v) * ((amp m w+amp m v)*cap m^2) =
        (v-w)*((w-cap m)+(v-cap m)) := by
      nlinarith only [amp_sq hw, amp_sq hv]
    have ha : 0 ≤ (amp m w+amp m v)*cap m^2 :=
      mul_nonneg (add_nonneg (amp_nn ..) (amp_nn ..)) (sq_nonneg _)
    rw [← abs_of_nonneg ha,← abs_mul,he,abs_mul,abs_sub_comm]
    exact mul_le_mul hx hb (abs_nonneg _) (by positivity)
  apply le_of_mul_le_mul_right _ (show 0 < 1/2*(cap m)^2 by positivity)
  calc
    _ ≤ |amp m w-amp m v| * ((amp m w+amp m v)*cap m^2) := by
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (by linarith [central_amp h,amp_nn m w]) (sq_nonneg _)) (abs_nonneg _)
    _ ≤ _ := hg.trans (by nlinarith [mul_nonneg hp.le (sq_nonneg (cap m))])

theorem amplitude_sandwich (h : Central m v) (hl : Large p m)
    (hd : |w-v| ≤ 16*((p.T:ℝ)+1)) :
    baseAmp p m v ≤ amp m w ∧ (1-p.ξ)*amp m w ≤ baseAmp p m v := by
  obtain ⟨ha,hb⟩ := abs_le.mp (amp_diff h hl hd)
  have he : baseAmp p m v = amp m v - p.ξ/8 :=
    max_eq_right (by linarith [central_amp h,p.xi_le])
  rw [he]
  have ht : 1/4 ≤ amp m w := by linarith [central_amp h,p.xi_le]
  constructor
  · linarith
  nlinarith [p.xi]

end QXY.Ray
