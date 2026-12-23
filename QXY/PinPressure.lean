module

public import QXY.PinArc
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A pressure gain per restored site, uniform in the period. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Polar

open QXY.Ray QXY.Rough Matrix NormedSpace
variable {m n : ℕ} {σ τ : State m n} {i j : Digit m} {x : Site n} {a : Arc n} {S V : Finset (Site n)}
  {c : ℝ} {A : Op m n}

theorem pin_total (r : Rates m) (hc : 0 ≤ c) (h : Sparse S) :
    let K := fixed m (halo S)
    let A := reduced S m
    K.loss A (kinetic m n 1) c ≤ -(r.profit*cap m^2*S.card)*K.weight A c := by
  let A := reduced S m
  let K := fixed m (halo S)
  have hs := reduced_sym S m
  have ha := reduced_nn S m
  have hp : 0 ≤ K.weight A c :=
    ((ha.smul hc).heat.mul K.input_nn).trace
  have hv : (halo S).card ≤ 5*S.card := halo_size S
  have ht : ((halo S).card:ℝ) ≤ 5*S.card := by exact_mod_cast hv
  have hr := r.cost_nn
  have hj := mul_le_mul_of_nonneg_right ht (show 0 ≤ (r.scale^2-1)*cap m^2*K.weight A c by positivity)
  have hn := mul_le_mul_of_nonneg_right (r.bill) (show 0 ≤ (S.card:ℝ)*K.weight A c by positivity)
  dsimp only
  rw [full_sum,collect (A:=reduced S m) _ _ (live S m) _ rfl]
  refine (sum_le_sum fun a _ => pin_line r hs ha hc a S).trans ?_
  rw [sum_sub_distrib,paid_sum h]
  refine (sub_le_sub (paid_le (halo S)
    (show 0 ≤ (r.scale^2-1)*cap m^2*K.weight A c by positivity)) le_rfl).trans ?_
  unfold K A at *
  linarith only [hn,hj]

theorem pin_pressure (r : Rates m) (hc : 0 ≤ c) (h : Sparse S)
    {R : ℝ} (hr : 1 ≤ R) (hg : Bound (pin m).gain R) :
    Real.exp (c*(r.profit*cap m^2*S.card))*(exp (c • reduced S m)).trace ≤
      (R^5)^S.card * (exp (c • kinetic m n 1)).trace := by
  let K := fixed m (halo S)
  let A := reduced S m
  let B := kinetic m n 1
  let v := r.profit*cap m^2*S.card
  have hK : Bound K.gain ((R^5)^S.card) := by
    rw [← pow_mul]
    exact ((pin m).exhibit_gain _ hg).mono (pow_le_pow_right₀ hr (halo_size S))
  have hu := K.bill ((reduced_sym S m).smul c) ((full_sym m n).smul c) hK (c*v)
  rw [Mixer.pull_smul,Matrix.mul_smul,Matrix.mul_smul,Matrix.mul_smul,trace_smul,trace_smul,
    smul_eq_mul,smul_eq_mul,Real.exp_neg,← div_eq_inv_mul] at hu
  have hh : K.loss A B c ≤ -v*K.weight A c := pin_total r hc h
  have hh' := mul_le_mul_of_nonneg_left hh hc
  rw [mul_comm (Real.exp _),← le_div_iff₀ (Real.exp_pos _)]
  refine (pin_weight (reduced_nn S m) hc (halo S)).trans (le_trans ?_ hu)
  change K.weight A c ≤ _
  unfold Mixer.loss Mixer.weight at *
  unfold K A B v at *
  linarith

end QXY.Polar
