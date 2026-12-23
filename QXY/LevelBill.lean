module

public import QXY.PaidField
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! An identical pair of tilted rates pays for the five possible truncation losses. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Polar

open QXY.Mark QXY.Ray QXY.Rough
variable {m n : ℕ} {σ τ : State m n} {x : Site n} {a c g : ℝ} {k l : ℕ}

def lossAt (σ τ : State m n) (x : Site n) (k : ℕ) := (rowAt σ τ x).H.bill k 0

theorem lossAt_nn (σ τ : State m n) (x : Site n) (k : ℕ) : 0 ≤ lossAt σ τ x k := by
  have h := (rowAt σ τ x).H.start
  rw [lossAt,Fund.bill,Exposure.tilt]
  positivity

theorem lossAt_mono (h : k ≤ l) :
    lossAt σ τ x k ≤ lossAt σ τ x l := by
  unfold lossAt Fund.bill
  rw [Exposure.tilt,pow_zero,mul_one,mul_one]
  exact div_le_div_of_nonneg_right (pow_le_pow_right₀ (by norm_num) h) (rowAt σ τ x).H.start.le

theorem InsideMeter.price (h : InsideMeter σ τ x) (hm : Tall m)
    (ha : 0 < a) (hc : 999*a ≤ c) :
    455*(rowAt σ τ x).lo^2 - 294/100 ≤ measuredPair a c σ τ x := by
  refine le_trans ?_ (observed_lower h.2.1 h.2.2 ha hc)
  have hp := cap_pos m
  have he : (rowAt σ τ x).lo^2*cap m ≤ averageSq σ τ x / cap m :=
    (le_div_iff₀ hp).mpr (by rw [mul_assoc,← sq]; exact h.range.1)
  linarith only [he,mul_le_mul_of_nonneg_left (show 500 ≤ cap m from hm)
    (sq_nonneg (rowAt σ τ x).lo)]

theorem InsideMeter.bill (h : InsideMeter σ τ x) (hm : Tall m)
    (ha : 0 < a) (hc : 999*a ≤ c)
    (hg : Real.log (1+9/20) * k - 96*(9/20) + measuredPair a c σ τ x ≤ g) :
    lossAt σ τ x k ≤ (1/2^29)*Real.exp g := by
  rw [lossAt,Fund.bill,Exposure.tilt,pow_zero,mul_one,one_div,← div_eq_inv_mul,
    div_le_div_iff₀ (rowAt σ τ x).H.start (by positivity)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (rowAt σ τ x).price (Real.exp_pos _).le)
  rw [← Real.exp_add,← Real.log_le_iff_le_exp (by positivity),
    Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow]
  push_cast
  linarith only [hg,h.price hm ha hc]

theorem out_of_range (hm : Tall m) (ha : 0 < a) (hc : 999*a ≤ c)
    (h : ¬InsideMeter σ τ x) : 199/10 ≤ measuredPair a c σ τ x := by
  have hp := cap_pos m
  have ht : 999/1000 ≤ c/(a+c) := by rw [le_div_iff₀ (by linarith)]; linarith
  by_cases he : gauge (σ x) ≤ 41 ∧ gauge (τ x) ≤ 41
  · refine le_trans ?_ (observed_lower he.1 he.2 ha hc)
    have hb : (225/1000:ℝ)^2*cap m ≤ averageSq σ τ x / cap m := by
      rw [le_div_iff₀ hp,mul_assoc,← sq]
      exact ((le_div_iff₀ (pow_pos hp _)).mp (lt_of_not_ge (fun hv => h ⟨hv,he⟩)).le)
    unfold Tall at hm
    linarith
  have hv : 41-11/10 ≤ signal (σ x)+signal (τ x) := by
    rcases not_and_or.mp he with h'|h'
    · have hu : signal (σ x) = 41 := min_eq_right (lt_of_not_ge h').le
      linarith only [hu,signal_floor (τ x)]
    have hu : signal (τ x) = 41 := min_eq_right (lt_of_not_ge h').le
    linarith only [hu,signal_floor (σ x)]
  exact le_trans (by norm_num : (199:ℝ)/10 ≤ (999/1000/2)*(41-11/10))
    (mul_le_mul (by linarith) hv (by norm_num) (by linarith))

end QXY.Polar
