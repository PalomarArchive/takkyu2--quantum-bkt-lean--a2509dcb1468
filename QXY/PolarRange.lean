module

public import QXY.DeficitLaw
public import QXY.HopPhase
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A common affine minorant for the meter and bounds on both endpoint spins and on their midpoint. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Polar

open QXY.Ray QXY.Rough QXY.Mark

variable {m n : ℕ} {σ τ : State m n} {x : Site n} {a c r : ℝ}

theorem normal_ray (hm : 196 ≤ spin m) (a : ℝ) :
    ∃ t ≥ (2:ℝ), ∀ β ≥ t, 999*a ≤ β-a ∧ ∀ n, Normal m n β := by
  obtain ⟨t,_,h⟩ := magnetometer hm
  refine ⟨max 2 (max t (1000*a)),le_max_left _ _,fun β hb =>
    ⟨?_,?_⟩⟩
  · linarith [le_max_right t (1000*a),le_max_right (2:ℝ) (max t (1000*a))]
  intro n S hs
  have hβ : 0 ≤ β := le_trans (by norm_num) ((le_max_left _ _).trans hb)
  refine le_trans ?_ (h β (le_trans (le_max_of_le_right (le_max_left _ _)) hb) S hs)
  exact sum_le_sum fun σ _ => mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (sum_le_sum fun _ _ => min_le_left ..)) (evol_nn hβ _ _ _ _)

theorem reading_lower {z : ℝ} (hz : 0 ≤ z) :
    73/80*z - 294/100 ≤ reading z := by
  have h : 0 < p z := by unfold p; positivity
  have hs := Real.log_le_sub_one_of_pos (show 0 < p z / 2^4 by positivity)
  rw [Real.log_div h.ne' (by norm_num),Real.log_pow] at hs
  unfold reading p at *
  push_cast at hs
  linarith [Real.log_two_lt_d9]

def averageSq (σ τ : State m n) (x : Site n) :=
  (mz (σ x)^2+mz (τ x)^2)/2

theorem signal_floor {m : ℕ} (i : Digit m) : -11/10 ≤ signal i := by
  refine le_min ?_ (by norm_num)
  have hp := cap_pos m
  have hh : 0 ≤ mz i^2/cap m := by positivity
  have he := Real.log_le_sub_one_of_pos (show 0 < p (mz i^2/cap m) by unfold p; positivity)
  unfold gauge reading p
  unfold p at he
  linarith

theorem observed_lower (hσ : gauge (σ x) ≤ 41) (hτ : gauge (τ x) ≤ 41) (ha : 0 < a) (hc : 999*a ≤ c) :
    91/100 * (averageSq σ τ x / cap m) - 294/100 ≤ measuredPair a c σ τ x := by
  have hp := cap_pos m
  have hh := add_pos_of_pos_of_nonneg ha (show 0 ≤ c by linarith)
  have h₁ : 999/1000 ≤ c/(a+c) := by rw [le_div_iff₀ hh]; linarith
  have h₂ : c/(a+c) ≤ 1 := by rw [div_le_one hh]; linarith
  have h (i : Digit m) : 73/80 * (mz i^2/cap m) - 294/100 ≤ gauge i :=
    reading_lower (by positivity)
  have he := mul_le_mul_of_nonneg_left (add_le_add (h (σ x)) (h (τ x)))
    (show 0 ≤ c/(a+c)/2 by linarith)
  rw [measuredPair,signal,signal,min_eq_left hσ,min_eq_left hτ]
  refine le_trans ?_ he
  rw [averageSq,div_right_comm,add_div]
  linarith only [h₂,mul_le_mul_of_nonneg_right
    (show 91/100 ≤ c/(a+c)*(73/80) by linarith)
    (show 0 ≤ mz (σ x)^2/cap m + mz (τ x)^2/cap m by positivity)]

def Protected (σ τ : State m n) (x : Site n) :=
  averageSq σ τ x ≤ (19/100:ℝ)^2 * cap m^2

theorem outside (hm : 700 ≤ cap m) (ha : 0 < a) (hc : 999*a ≤ c)
    (h : ¬Protected σ τ x) : 199/10 ≤ measuredPair a c σ τ x := by
  have hp := cap_pos m
  have ht : 999/1000 ≤ c/(a+c) := by rw [le_div_iff₀ (by linarith)]; linarith
  by_cases he : gauge (σ x) ≤ 41 ∧ gauge (τ x) ≤ 41
  · refine le_trans ?_ (observed_lower he.1 he.2 ha hc)
    have hb : (19/100:ℝ)^2 * cap m ≤ averageSq σ τ x / cap m := by
      rw [le_div_iff₀ hp,mul_assoc,← sq]
      exact (lt_of_not_ge h).le
    linarith
  have hv : 41-11/10 ≤ signal (σ x)+signal (τ x) := by
    rcases not_and_or.mp he with h'|h'
    · have hu : signal (σ x) = 41 := min_eq_right (lt_of_not_ge h').le
      linarith only [hu,signal_floor (τ x)]
    have hu : signal (τ x) = 41 := min_eq_right (lt_of_not_ge h').le
    linarith only [hu,signal_floor (σ x)]
  exact le_trans (by norm_num : (199:ℝ)/10 ≤ (999/1000/2)*(41-11/10))
    (mul_le_mul (by linarith) hv (by norm_num) (by linarith))

theorem mid_sq (σ τ : State m n) (x : Site n) :
    (Mark.phase σ τ x).c^2*cap m^2 ≤ averageSq σ τ x := by
  have hp := cap_pos m
  rw [← mul_pow]
  change ((_ / cap m)*cap m)^2 ≤ _
  rw [div_mul_cancel₀ _ hp.ne']
  unfold averageSq mz
  nlinarith [sq_nonneg ((↑(σ x).val:ℝ)-(τ x).val)]

theorem mid_bound (h : averageSq σ τ x ≤ r^2*cap m^2) (hr : 0 ≤ r) :
    |(Mark.phase σ τ x).c| ≤ r := by
  apply le_of_sq_le_sq _ hr
  rw [sq_abs]
  exact le_of_mul_le_mul_right ((mid_sq σ τ x).trans h) (pow_pos (cap_pos m) _)

end QXY.Polar
