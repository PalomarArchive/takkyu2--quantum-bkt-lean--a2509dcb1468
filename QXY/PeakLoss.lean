module

public import QXY.ArcTax
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Margins for the two tilted comparisons, independent of the size of the torus. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Polar

open QXY.Ray QXY.Rough Matrix NormedSpace
variable {m n : ℕ} {σ τ : State m n} {i j : Digit m} {x : Site n} {a : Arc n} {S V : Finset (Site n)}
  {c : ℝ} {A : Op m n}

namespace Tilt

variable {t : Tilt m} {δ : ℝ}

variable {R T : ℝ}

theorem peak_base (hp : t.Peak S c) :
    (exp (c • kinetic m n 1)).trace ≤ t.mass S c :=
  (mass_empty t n c).symm.le.trans (hp _ (empty_subset _))

theorem peak_pos (hc : 0 ≤ c) (hp : t.Peak S c) : 0 < t.mass S c :=
  (((gen_nn (fun _ => zero_le_one) m).smul hc).trace_exp_pos).trans_le (peak_base hp)

theorem peak_active (r : Rates m) (hg : Bound t.active.gain R) (hr : 1 ≤ R)
    (hc : 0 < c) (hp : t.Peak S c) (he : R ≤ Real.exp (c*(δ*r.share*cap m^2))) :
    -(δ*r.share*cap m^2*S.card*t.mass S c) ≤
      (t.gates S).loss (kinetic m n 1) (kinetic m n 1) c := by
  refine (t.gates S).fee (full_sym ..) (full_sym ..) (t.active.exhibit_gain S hg) hc ?_
  rw [show c*(δ*r.share*cap m^2*(S.card:ℝ)) = S.card*(c*(δ*r.share*cap m^2)) by ring,Real.exp_nat_mul]
  exact mul_le_mul (pow_le_pow_left₀ (by linarith) he _) (peak_base hp)
    ((heat_pos hc.le m n).trace) (by positivity)

theorem peak_stay (hg : Bound t.stay.gain R) (hr : 1 ≤ R)
    (ht : 1 ≤ T) (hk : Bound (pin m).gain T) (r : Rates m)
    (hc : 0 < c) (h : Sparse S) (hp : t.Peak S c) (he : R*T^5 ≤ Real.exp (c*(1/100*cap m^2))) :
    (r.profit-1/100)*cap m^2*S.card*t.mass S c ≤
      (t.bars S).loss (kinetic m n 1) (reduced S m) c := by
  have hv : (t.bars S).weight (kinetic m n 1) c = t.mass S c := by
    rw [Mixer.weight,gate_input]; rfl
  have hh := (t.bars S).fee (r := -((r.profit-1/100)*cap m^2*S.card)) (full_sym m n) (reduced_sym S m)
    (t.stay.exhibit_gain S hg) hc
  rw [hv,neg_mul,neg_neg] at hh
  apply hh
  have hs := pin_pressure r hc.le h ht hk
  apply le_of_mul_le_mul_left _ (Real.exp_pos (c*(r.profit*cap m^2*S.card)))
  rw [mul_left_comm,← mul_assoc (Real.exp _) (Real.exp _),← Real.exp_add,
    show c*(r.profit*cap m^2*S.card)+c* -((r.profit-1/100)*cap m^2*S.card) =
      S.card*(c*(1/100*cap m^2)) by ring,Real.exp_nat_mul]
  refine (mul_le_mul_of_nonneg_left hs
    (pow_nonneg (zero_le_one.trans hr) S.card)).trans ?_
  rw [← mul_assoc,← mul_pow]
  exact mul_le_mul (pow_le_pow_left₀ (mul_nonneg (zero_le_one.trans hr) (pow_nonneg (zero_le_one.trans ht) _)) he _) (peak_base hp)
    (heat_pos hc.le m n).trace (by positivity)

theorem no_peak (r : Rates m) (ht : t.Admissible δ) (hd : 0 < δ)
    (h : Sparse S) (hs : S.Nonempty) (hc : 0 ≤ c) (hp : t.Peak S c)
    (ha : -(δ*r.share*cap m^2*S.card*t.mass S c) ≤
      (t.gates S).loss (kinetic m n 1) (kinetic m n 1) c)
    (hb : (r.profit-1/100)*cap m^2*S.card*t.mass S c ≤
      (t.bars S).loss (kinetic m n 1) (reduced S m) c) : False := by
  have h₀ : 0 < (S.card:ℝ) := by exact_mod_cast card_pos.mpr hs
  have h₁ := peak_pos hc hp
  have h₂ := cap_pos m
  have h₃ := upper ht hd.le h hc hp
  linarith only [h₃,ha,mul_le_mul_of_nonneg_left hb hd.le,
    mul_lt_mul_of_pos_right r.margin (show 0 < δ*cap m^2*S.card*t.mass S c by positivity)]

end Tilt

end QXY.Polar
