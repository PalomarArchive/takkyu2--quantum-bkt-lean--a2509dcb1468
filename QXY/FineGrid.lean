module

public import QXY.Normal
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Periodizing a Gaussian over a finer rational grid suppresses the first Fourier harmonics. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Pulse

open QXY.Ray QXY.Rough Real

variable {r q : ℝ} {d : ℕ}

theorem narrow_theta (hr : 0 < r) (hq : Real.exp (-π*(π/r)) ≤ q)
    (hu : q < 1/4) (x : ℝ) :
    HasSum (fun k : ℤ => Real.exp (-r * (k+x)^2)) (theta r x) := by
  have ht := (theta_compare hr hq (by linarith) x x).1
  exact (show Summable (fun k : ℤ => Real.exp (-r * (k+x)^2)) from by
    by_contra he; exact ht.ne' (tsum_eq_zero_of_not_summable he)).hasSum

theorem grid_theta [NeZero d] (hr : 0 < r) (hq : Real.exp (-π*(π/r)) ≤ q)
    (hu : q < 1/4) (x : ℝ) :
    gridMean d (fun v => theta r (x+v)) = theta (r/(d:ℝ)^2) (d*x) / d := by
  have hd : 0 < (d:ℝ) := by exact_mod_cast NeZero.pos d
  have hq' : Real.exp (-π*(π/(r/(d:ℝ)^2))) ≤ q := by
    have hh : (1:ℝ) ≤ d := by exact_mod_cast NeZero.pos d
    rw [show -π*(π/(r/(d:ℝ)^2)) = -π*(π/r)*(d:ℝ)^2 by field_simp]
    have hz := mul_le_mul_of_nonpos_left (one_le_pow₀ (n:=2) hh)
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr pi_pos.le) (div_pos pi_pos hr).le)
    rw [mul_one] at hz
    exact (Real.exp_le_exp.mpr hz).trans hq
  let e := (Equiv.prodComm (Fin d) ℤ).trans (Int.divModEquiv d).symm
  have ht := e.hasSum_iff.mpr (narrow_theta (by positivity) hq' hu (d*x))
  have h : HasSum (fun k : Fin d => theta r (x+mark k)) (theta (r/(d:ℝ)^2) (d*x)) := by
    refine ht.prod_fiberwise fun i => (narrow_theta hr hq hu _).congr_fun fun j => ?_
    simp only [Function.comp_apply,e,Equiv.trans_apply,Equiv.prodComm_apply,Prod.swap_prod_mk,
      Int.divModEquiv_symm_apply,mark]
    congr 1
    push_cast
    field_simp
    ring
  rw [gridMean,← h.tsum_eq,tsum_fintype]

theorem fine_rate (hr : 0 < r) (hq : Real.exp (-π*(π/r)) ≤ q)
    (hd : 2 ≤ d) : Real.exp (-π*(π/(r/(d:ℝ)^2))) ≤ q^4 := by
  have hh : (2:ℝ) ≤ d := by exact_mod_cast hd
  have hp : 0 < (d:ℝ) := by linarith
  refine le_trans ?_ (pow_le_pow_left₀ (Real.exp_pos _).le hq _)
  rw [← Real.exp_nat_mul,Real.exp_le_exp,show -π*(π/(r/(d:ℝ)^2)) =
    -π*(π/r)*(d:ℝ)^2 by field_simp,mul_comm _ (-π*(π/r))]
  exact mul_le_mul_of_nonpos_left (by norm_num; nlinarith)
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr pi_pos.le) (by have := pi_pos; positivity))

end QXY.Pulse
