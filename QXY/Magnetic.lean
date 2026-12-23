module

public import QXY.TiltBudget
public import QXY.TrialPressure
public import QXY.PolarRatio
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A uniform exponential moment for the total squared magnetization at low temperature. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Rough

open QXY.Ray Matrix NormedSpace

variable {m n : ℕ} {c : ℝ}

def energyCut (m n : ℕ) := (4*cap m^2-8*cap m)*vol n

theorem field_nn (σ : State m n) : 0 ≤ field σ :=
  div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (mul_pos (by norm_num) (cap_pos _)).le

theorem field_upper (σ : State m n) : field σ ≤ cap m * vol n := by
  have hp := cap_pos m
  have hh (j : Digit m) : mz j ^ 2 ≤ cap m ^ 2 :=
    sq_le_sq.mpr ((mz_bound j).trans ((show spin m ≤ cap m by unfold cap; linarith).trans
      (le_abs_self _)))
  rw [field,div_le_iff₀ (by positivity)]
  refine (sum_le_sum (s := univ) fun x _ => hh (σ x)).trans ?_
  rw [sum_const,card_univ,nsmul_eq_mul,← vol]
  linarith [mul_nonneg (vol_pos n).le (sq_nonneg (cap m))]

theorem state_surcharge (m n : ℕ) :
    (diagonal (Real.exp ∘ field (m:=m) (n:=n))).trace ≤ Real.exp (3*cap m*vol n) := by
  simp only [trace,diag_apply,diagonal_apply_eq,Function.comp_apply]
  refine (sum_le_sum (fun σ _ => Real.exp_le_exp.mpr (field_upper σ))).trans ?_
  rw [sum_const,card_univ,nsmul_eq_mul,state_exp,← Real.exp_add,Real.exp_le_exp]
  have he : Real.log ((m:ℝ)+2) ≤ 2*cap m := by
    rw [cap_twice]
    linarith [Real.log_le_sub_one_of_pos (show (0:ℝ)<m+2 by positivity)]
  linarith [mul_le_mul_of_nonneg_right he (vol_pos n).le]

theorem cut_pressure (hc : 1 ≤ c) (m n : ℕ) :
    Real.exp (energyCut m n*c) * (diagonal (Real.exp ∘ field (m:=m) (n:=n))).trace ≤
      part m n c := by
  refine (mul_le_mul_of_nonneg_left (state_surcharge m n) (Real.exp_pos _).le).trans
    (le_trans ?_ (coherent_pressure m n c))
  rw [← Real.exp_add,Real.exp_le_exp,energyCut]
  have he : (4*cap m^2-8*cap m)*c + 3*cap m ≤ 4*spin m^2*c := by
    have ht := mul_le_mul_of_nonneg_right hc (cap_pos m).le
    have hpos := cap_pos m
    unfold cap at *
    linarith
  linarith only [mul_le_mul_of_nonneg_right he (vol_pos n).le]

theorem row_cut (σ : State m n) :
    boost (kinetic m n 1) field σ ≤ energyCut m n - 4*cap m*(field σ-2*vol n) := by
  refine (boost_loss σ).trans_eq ?_
  unfold energyCut field
  have hp := cap_pos m
  field_simp
  ring

theorem magnetic_moment (hc : 1 ≤ c) (m n : ℕ) :
    (∑ σ, Real.exp (field σ) * evol m n c σ σ) ≤ Real.exp (2*vol n) * part m n c := by
  have hh : c • kinetic m n 1 = kinetic m n c := by rw [kinetic_scale,mul_one]
  have hp := cut_pressure hc m n
  unfold part evol at hp
  rw [← hh] at hp
  have ht : 0 < c := by linarith
  have h := moment_criterion (A := kinetic m n 1) (gen_symm m (fun _ => rfl)) (gen_nn (fun _ => zero_le_one) m)
    ht (mul_pos (show (0:ℝ)<4 by norm_num) (cap_pos m)) row_cut hp field_nn
    (fun i => by rw [hh]; exact evol_nn ht.le m n i i)
  rw [hh] at h
  exact h

end QXY.Rough
