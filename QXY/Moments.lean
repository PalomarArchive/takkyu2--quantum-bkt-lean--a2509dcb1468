module

public import QXY.Fourier
public import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The first two derivatives are dominated by the series at four times the coupling. -/

@[expose] public section
noncomputable section

open Classical Finset Matrix NormedSpace

namespace QXY

variable {m n : ℕ} {c J β : ℝ}

theorem closed_scale (m : ℕ) (c r : ℝ) (u : List (Arc n)) :
    closed m (r * c) u = closed m c u * r ^ u.length := by
  simp only [closed, bare, wt, factor_const, mul_pow]
  ring

theorem wind_abs (i : Bool) (u : List (Arc n)) :
    |(wind i u : ℝ)| ≤ (u.length : ℝ) := by exact_mod_cast wind_le i u

theorem wind_pow (i : Bool) (u : List (Arc n)) :
    |(wind i u : ℝ)| ≤ (2 : ℝ) ^ u.length :=
  (wind_abs i u).trans (by exact_mod_cast (Nat.lt_two_pow_self (n := u.length)).le)

theorem wind_sq (i : Bool) (u : List (Arc n)) :
    (wind i u : ℝ) ^ 2 ≤ (4 : ℝ) ^ u.length := by
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, mul_comm, pow_mul, ← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (wind_pow i u) _

def harmonic (m n : ℕ) (c : ℝ) (i : Bool) (l : ℕ) (θ : ℝ) : ℝ :=
  level (n := n) l (fun u => closed m c u * oscillation i θ u)

def velocity (m n : ℕ) (c : ℝ) (i : Bool) (l : ℕ) (θ : ℝ) : ℝ :=
  level (n := n) l (fun u =>
    closed m c u * (-Real.sin (θ * wind i u) * wind i u))

def acceleration (m n : ℕ) (c : ℝ) (i : Bool) (l : ℕ) (θ : ℝ) : ℝ :=
  level (n := n) l (fun u =>
    closed m c u * (-(Real.cos (θ * wind i u) * wind i u) * wind i u))

theorem deriv_harmonic (m n : ℕ) (c : ℝ) (i : Bool) (l : ℕ) (θ : ℝ) :
    HasDerivAt (harmonic m n c i l) (velocity m n c i l θ) θ := by
  unfold harmonic velocity level oscillation
  apply HasDerivAt.fun_sum
  intro p _
  simpa only [one_mul] using (((hasDerivAt_id' θ).mul_const
    (wind i (List.ofFn p) : ℝ)).cos.const_mul (closed m c (List.ofFn p)))

theorem deriv_velocity (m n : ℕ) (c : ℝ) (i : Bool) (l : ℕ) (θ : ℝ) :
    HasDerivAt (velocity m n c i l) (acceleration m n c i l θ) θ := by
  unfold velocity acceleration level
  apply HasDerivAt.fun_sum
  intro p _
  simpa only [one_mul, Pi.neg_apply] using (((((hasDerivAt_id' θ).mul_const
    (wind i (List.ofFn p) : ℝ)).sin.neg).mul_const (wind i (List.ofFn p) : ℝ)).const_mul
      (closed m c (List.ofFn p)))

def envelope (m n : ℕ) (c : ℝ) (l : ℕ) : ℝ := level (n := n) l (closed m (4 * c))

theorem summable_envelope (m n : ℕ) (c : ℝ) : Summable (envelope m n c) :=
  (level_sum (fun _ => 4 * c) (1 : Op m n)).summable

theorem norm_level {f g : List (Arc n) → ℝ} (h : ∀ u, |f u| ≤ g u) (l : ℕ) :
    ‖level l f‖ ≤ level l g := by
  refine (norm_sum_le _ _).trans (sum_le_sum fun p _ => ?_)
  rw [Real.norm_eq_abs]
  exact h _

theorem velocity_bound (hc : 0 ≤ c) (m n : ℕ) (i : Bool) (l : ℕ) (θ : ℝ) :
    ‖velocity m n c i l θ‖ ≤ envelope m n c l := by
  apply norm_level
  intro u
  rw [closed_scale, abs_mul, abs_of_nonneg (closed_nn hc m u), abs_mul, abs_neg]
  refine mul_le_mul_of_nonneg_left ?_ (closed_nn hc m u)
  refine (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_sin_le_one _)).trans ?_
  exact (wind_pow i u).trans (pow_le_pow_left₀ (by norm_num) (by norm_num) _)

theorem acceleration_bound (hc : 0 ≤ c) (m n : ℕ) (i : Bool) (l : ℕ) (θ : ℝ) :
    ‖acceleration m n c i l θ‖ ≤ envelope m n c l := by
  apply norm_level
  intro u
  rw [closed_scale, abs_mul, abs_of_nonneg (closed_nn hc m u), abs_mul, abs_neg, abs_mul, mul_assoc,
    ← sq, sq_abs]
  refine mul_le_mul_of_nonneg_left ?_ (closed_nn hc m u)
  exact (mul_le_of_le_one_left (sq_nonneg _) (Real.abs_cos_le_one _)).trans (wind_sq i u)

def speed (m n : ℕ) (c : ℝ) (i : Bool) (θ : ℝ) : ℝ :=
  ∑' l, velocity m n c i l θ

theorem speed_zero (m n : ℕ) (c : ℝ) (i : Bool) : speed m n c i 0 = 0 := by
  simp [speed, velocity, level]

theorem deriv_Z (hc : 0 ≤ β * J) (m n : ℕ) (i : Bool) (θ : ℝ) :
    HasDerivAt (twistedZ m n J β i) (speed m n (β * J) i θ) θ := by
  have e : (fun z => ∑' l, harmonic m n (β * J) i l z) = twistedZ m n J β i :=
    funext fun z => (angle_sum m n J β i z).tsum_eq
  rw [← e]
  exact hasDerivAt_tsum (summable_envelope m n _) (deriv_harmonic m n _ i)
    (velocity_bound hc m n i) (angle_sum m n J β i 0).summable θ

theorem deriv_speed (hc : 0 ≤ c) (m n : ℕ) (i : Bool) :
    HasDerivAt (speed m n c i) (∑' l, acceleration m n c i l 0) 0 := by
  apply hasDerivAt_tsum (y₀ := 0) (summable_envelope m n c) (deriv_velocity m n c i)
    (acceleration_bound hc m n i)
  simp [velocity, level]

def moment (m : ℕ) (c : ℝ) (i : Bool) (u : List (Arc n)) : ℝ :=
  closed m c u * (wind i u : ℝ)^2

theorem moment_sum (hc : 0 ≤ β * J) (m n : ℕ) (i : Bool) :
    HasSum (fun l => level (n := n) l (moment m (β * J) i))
      (U m n J β i * Z m n J β) := by
  have h₁ : deriv (fun θ => Real.log (twistedZ m n J β i θ)) =
      speed m n (β * J) i / twistedZ m n J β i :=
    funext fun θ => ((deriv_Z hc m n i θ).log (twistedZ_pos ..).ne').deriv
  have h₂ := ((deriv_speed hc m n i).div (deriv_Z hc m n i 0)
    (twistedZ_pos ..).ne').deriv
  have hz := twistedZ_pos m n J β i 0
  rw [zero_angle] at hz
  rw [zero_angle, speed_zero, mul_zero, sub_zero] at h₂
  have h₃ : U m n J β i * Z m n J β = -∑' l, acceleration m n (β * J) i l 0 := by
    rw [U, h₁, h₂]
    field_simp
  rw [h₃]
  have hsum := (summable_envelope m n (β * J)).of_norm_bounded
    (fun l => acceleration_bound hc m n i l 0)
  refine hsum.hasSum.neg.congr_fun fun l => ?_
  simp [moment, level, acceleration, sq]

end QXY
