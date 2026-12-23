module

public import QXY.FineGrid
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A relative error estimate uniform over the real center of a Gaussian. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Pulse

open QXY.Ray QXY.Rough Real
variable {d : ℕ} {r q a : ℝ}

def headTerm (r : ℝ) := (π/r)^((1:ℝ)/2)
def error (q : ℝ) := 2*q/(1-q)

theorem head_term [NeZero d] (hr : 0 < r) : headTerm (r/(d:ℝ)^2) = headTerm r * d := by
  have hd : 0 < (d:ℝ) := by exact_mod_cast NeZero.pos d
  rw [headTerm,headTerm,← Real.sqrt_eq_rpow,← Real.sqrt_eq_rpow,
    show π/(r/(d:ℝ)^2) = (π/r)*(d:ℝ)^2 by field_simp,
    Real.sqrt_mul' _ (sq_nonneg _),Real.sqrt_sq hd.le]

theorem mean_bound [NeZero d] (hr : 0 < r) (hq : Real.exp (-π*(π/r)) ≤ q)
    (hu : q < 1/4) (hd : 2 ≤ d) (x : ℝ) :
    |gridMean d (fun u => theta r (x+u)) - headTerm r| ≤ headTerm r * error (q^4) := by
  have hq' : 0 < q := (Real.exp_pos _).trans_le hq
  have hd' : 0 < (d:ℝ) := by exact_mod_cast NeZero.pos d
  have hl : q^4 < 1 := pow_lt_one₀ hq'.le (by linarith) (by decide)
  have he : |theta (r/(d:ℝ)^2) (d*x) - headTerm (r/(d:ℝ)^2)| ≤
      headTerm (r/(d:ℝ)^2) * error (q^4) :=
    theta_bound (by positivity) (fine_rate hr hq hd) hl _
  rw [head_term hr] at he
  rw [grid_theta hr hq hu,div_sub' hd'.ne',abs_div,abs_of_pos hd',div_le_iff₀ hd']
  rw [mul_comm (d:ℝ) (headTerm _)]
  linarith

theorem error_cap (hq : 0 < q) (hu : q < 1/4)
    (hc : 2*(1+q^3) ≤ a*(1-3*q)) :
    error (q^4)+error q ≤ a*q * (1-error q) := by
  have hh : 0 < 1-q := by linarith
  have he : q^4 ≤ q := pow_le_of_le_one hq.le (by linarith) (by decide)
  refine (add_le_add_left (div_le_div_of_nonneg_left (by positivity)
    hh (sub_le_sub_left he 1) : error (q^4) ≤ 2*q^4/(1-q)) (error q)).trans ?_
  rw [error,← add_div]
  field_simp
  linarith [mul_le_mul_of_nonneg_right hc hq.le]

theorem grid_diff [NeZero d] (hr : 0 < r) (hq : Real.exp (-π*(π/r)) ≤ q)
    (hu : q < 1/4) (ha : 0 ≤ a) (hc : 2*(1+q^3) ≤ a*(1-3*q)) (x : ℝ) :
    |gridMean d (fun u => theta r (x+u)) - theta r x| ≤ a*q*theta r x := by
  have hq' : 0 < q := (Real.exp_pos _).trans_le hq
  rcases eq_or_ne d 1 with h|h
  · subst d
    simpa [gridMean,mark] using mul_nonneg (mul_nonneg ha hq'.le)
      (theta_compare hr hq (by linarith) x x).1.le
  have hd : 2 ≤ d := by have := NeZero.pos d; omega
  have he : |theta r x - headTerm r| ≤ headTerm r * error q :=
    theta_bound hr hq (by linarith) _
  have hh := error_cap hq' hu hc
  refine (abs_sub_le _ (headTerm r) _).trans ?_
  rw [abs_sub_comm (headTerm r)]
  refine (add_le_add (mean_bound hr hq hu hd x) he).trans ?_
  rw [← mul_add]
  have hp : 0 ≤ headTerm r := by unfold headTerm; positivity
  refine (mul_le_mul_of_nonneg_left hh hp).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (by linarith [(abs_le.mp he).1]) (by positivity)

end QXY.Pulse
