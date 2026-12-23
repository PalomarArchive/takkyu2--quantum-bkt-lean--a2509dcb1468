module

public import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Uniform periodization of translated Gaussians on a line. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Rough

open Real

def series (a t : ℝ) (k : ℤ) :=
  Complex.exp (-π * (a:ℂ) * k^2 + 2 * π * (-(t:ℂ) * Complex.I) * k)

def theta (r t : ℝ) := ∑' k : ℤ, Real.exp (-r * (k+t)^2)

theorem geom_int {q : ℝ} (hq : 0 ≤ q) (hq' : q < 1) :
    HasSum (fun k : ℤ => q ^ k.natAbs) ((1-q)⁻¹ + (1-q)⁻¹ - 1) := by
  have h : HasSum (fun k : ℕ => q ^ (k:ℤ).natAbs) ((1-q)⁻¹) :=
    hasSum_geometric_of_lt_one hq hq'
  have h' : HasSum (fun k : ℕ => q ^ (-(k:ℤ)).natAbs) ((1-q)⁻¹) := by
    simpa using h
  simpa using HasSum.of_nat_of_neg (f := fun k : ℤ => q ^ k.natAbs) h h'

theorem series_norm {a : ℝ} (ha : 0 < a) (t : ℝ) (k : ℤ) :
    ‖series a t k‖ ≤ Real.exp (-π*a) ^ k.natAbs := by
  rw [series,Complex.norm_exp,← Real.exp_nat_mul,Real.exp_le_exp]
  have he : (-(π:ℂ) * (a:ℂ) * k^2 + 2 * π * (-(t:ℂ) * Complex.I) * k).re =
      -π*a*(k:ℝ)^2 := by
    rw [show (-(π:ℂ) * (a:ℂ) * k^2) = ((-π*a*(k:ℝ)^2:ℝ):ℂ) by push_cast; rfl]
    rw [Complex.add_re,Complex.ofReal_re]
    simp
  rw [he,mul_comm (k.natAbs:ℝ)]
  apply mul_le_mul_of_nonpos_left _ (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr pi_pos.le) ha.le)
  rw [Nat.cast_natAbs,Int.cast_abs]
  rw [← sq_abs]
  by_cases hk : k = 0
  · simp [hk]
  have : 1 ≤ |(k:ℝ)| := by exact_mod_cast (Int.one_le_abs hk)
  nlinarith

theorem theta_poisson {r : ℝ} (hr : 0 < r) (t : ℝ) :
    (theta r t:ℂ) = (((π/r)^((1:ℝ)/2):ℝ):ℂ) * ∑' k, series (π/r) t k := by
  have ha : 0 < π/r := div_pos pi_pos hr
  have h := Complex.tsum_exp_neg_quadratic (a := ((π/r:ℝ):ℂ))
    (by simpa using ha) (-(t:ℂ) * Complex.I)
  rw [theta,Complex.ofReal_tsum]
  unfold series
  rw [h,Complex.ofReal_cpow ha.le,← mul_assoc]
  have hp : (π:ℂ) ≠ 0 := by exact_mod_cast pi_pos.ne'
  have hr' : (r:ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have hq : ((π/r:ℝ):ℂ) ^ (1/2:ℂ) ≠ 0 := by
    have he := Complex.ofReal_cpow ha.le ((1:ℝ)/2)
    simp only [Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat] at he
    rw [Complex.ofReal_div,← he]
    exact_mod_cast (Real.rpow_pos_of_pos ha _).ne'
  simp only [Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat] at hq ⊢
  rw [mul_one_div,div_self hq,one_mul]
  refine tsum_congr fun k => ?_
  rw [Complex.ofReal_exp]
  congr 1
  push_cast
  rw [show Complex.I * (-(t:ℂ)*Complex.I) = t by
    rw [mul_left_comm,Complex.I_mul_I]; ring]
  field_simp

theorem series_bound {a q : ℝ} (ha : 0 < a) (hq : Real.exp (-π*a) ≤ q)
    (hu : q < 1) (t : ℝ) :
    ‖(∑' k, series a t k) - 1‖ ≤ 2*q/(1-q) := by
  let δ (k : ℤ) : ℝ := if k = 0 then 1 else 0
  have hδ : HasSum δ 1 := hasSum_ite_eq 0 1
  have hδ' : HasSum (fun k => (δ k : ℂ)) 1 := by
    refine (hasSum_ite_eq (0:ℤ) (1:ℂ)).congr_fun fun i => ?_
    by_cases h : i = 0 <;> simp [δ,h]
  have h := geom_int ((Real.exp_pos _).le.trans hq) hu
  have hs (k : ℤ) := (series_norm ha t k).trans
    (pow_le_pow_left₀ (Real.exp_pos _).le hq k.natAbs)
  have h₁ := h.summable.of_norm_bounded hs
  have h₂ : HasSum (fun k => series a t k - (δ k : ℂ)) ((∑' k, series a t k) - 1) :=
    h₁.hasSum.sub hδ'
  have hb (k : ℤ) : ‖series a t k - (δ k : ℂ)‖ ≤ q ^ k.natAbs - δ k := by
    by_cases he : k = 0
    · simp [series,δ,he]
    simpa [δ,he] using hs k
  refine le_trans (h₂.norm_le_of_bounded (h.sub hδ) hb) ?_
  have := sub_pos.mpr hu
  refine le_of_eq ?_
  field_simp
  ring

theorem theta_bound {r q : ℝ} (hr : 0 < r) (hq : Real.exp (-π*(π/r)) ≤ q)
    (hu : q < 1) (t : ℝ) :
    |theta r t - (π/r)^((1:ℝ)/2)| ≤ (π/r)^((1:ℝ)/2) * (2*q/(1-q)) := by
  let b := (π/r)^((1:ℝ)/2)
  have hb : 0 < b := by unfold b; have := pi_pos; positivity
  have h := series_bound (div_pos pi_pos hr) hq hu t
  rw [← Real.norm_eq_abs,← Complex.norm_real,Complex.ofReal_sub,theta_poisson hr]
  change ‖(b:ℂ) * _ - (b:ℂ)‖ ≤ b * _
  rw [← mul_sub_one, norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hb]
  exact mul_le_mul_of_nonneg_left h hb.le

theorem theta_compare {r q : ℝ} (hr : 0 < r) (hq : Real.exp (-π*(π/r)) ≤ q)
    (hu : 4*q < 1) (t s : ℝ) :
    0 < theta r t ∧ (1-4*q)*theta r s ≤ theta r t := by
  let b := (π/r)^((1:ℝ)/2)
  have hb : 0 < b := by unfold b; have := pi_pos; positivity
  have hq' : 0 < q := (Real.exp_pos _).trans_le hq
  have hy : q < 1 := by linarith
  have h₁ := (abs_le.mp (theta_bound hr hq hy t)).1
  have h₂ := (abs_le.mp (theta_bound hr hq hy s)).2
  refine ⟨?_,?_⟩
  · have ht : b*(2*q/(1-q)) < b := by
      apply mul_lt_of_lt_one_right hb
      rw [div_lt_iff₀ (by linarith)]
      linarith
    change -(b * _) ≤ theta r t - b at h₁
    linarith
  have hc : (1-4*q)*(b + b * (2*q/(1-q))) ≤ b - b * (2*q/(1-q)) := by
    have hs : 0 < 1-q := by linarith
    field_simp
    nlinarith
  exact (mul_le_mul_of_nonneg_left (sub_le_iff_le_add'.mp h₂)
    (by linarith : 0 ≤ 1-4*q)).trans (hc.trans (by unfold b; linarith))

end QXY.Rough
