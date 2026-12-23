module

public import QXY.TimeSlab
public import QXY.Burst
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! An exponential moment bound for crowded clocks throughout the entire low-temperature ray. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Ray

open Matrix NormedSpace

variable {n m K : ℕ} {a c : ℝ}

theorem speed_factor (S : Finset (Site n)) (a : ℝ) (u : List (Arc n)) :
    factor (speedUp a S) u = Real.exp (loadOn S u) * factor (fun _ => a) u := by
  induction u with
  | nil => simp [loadOn,frequency,factor]
  | cons v u ih =>
    change speedUp a S v * factor (speedUp a S) u = _ * (a*factor (fun _ => a) u)
    rw [ih,load_cons,Real.exp_add,speedUp,excessRate]
    by_cases hv : v ∈ incident S
    · rw [bit_true hv,ite_eq_left hv]; ring
    rw [bit_false hv,ite_eq_right hv,Real.exp_zero]; ring

theorem burst_entry (S : Finset (Site n)) (ha : 0 ≤ a) (σ τ : State m n) (K : ℕ) :
    Real.exp ((K:ℝ)/2*S.card) *
      (∑' t : Term n, stepEntry a σ τ t * bit (∀ x ∈ S, Crowded K (word t) x)) ≤
      exp (gen m n (speedUp a S)) σ τ := by
  have hs := ((step_weight ha σ τ).mask
    (fun t => ∀ x ∈ S, Crowded K (word t) x)).sum.hasSum
  refine hasSum_le (fun t => ?_) (hs.mul_left _) (entry_sum (speedUp_nn ha S) σ τ)
  by_cases ht : ∀ x ∈ S, Crowded K (word t) x
  · rw [bit_true ht,mul_one,← const_entry,entry,entry,speed_factor]
    have h₁ := Real.exp_le_exp.mpr (crowded_load ht)
    have h₂ := mul_le_mul_of_nonneg_right h₁ ((step_weight ha σ τ).nn t)
    rw [← const_entry,entry] at h₂
    linarith only [h₂]
  rw [bit_false ht,mul_zero,mul_zero]
  exact entry_nn (speedUp_nn ha S) σ τ t

theorem burst_trace (S : Finset (Site n)) (ha : 0 ≤ a) (hc : 0 ≤ c) (K m : ℕ) :
    Real.exp ((K:ℝ)/2*S.card) *
      observe a (exterior m n hc) (fun _ u => ∀ x ∈ S, Crowded K u x) ≤
      Real.exp (24 * (a*cap m^2) * S.card) * part m n (a+c) := by
  refine le_trans ?_ (slab_speed ha hc S m)
  rw [see_small ha hc (fun u => ∀ x ∈ S, Crowded K u x),trace,mul_sum]
  refine sum_le_sum fun σ _ => ?_
  rw [diag_apply,Matrix.mul_apply,mul_sum]
  refine sum_le_sum fun τ _ => ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (burst_entry S ha σ τ K) (HasSum.nonneg
    (step_weight hc τ σ).nn (step_sum hc τ σ))

theorem burst_tail (p : Settings) (hc : 0 ≤ c) (m n : ℕ) :
    StrictLight (sliceTime p m) (exterior m n hc) (excess p (exterior m n hc)) := by
  intro S hS
  have hh := slice_pos p m
  have he := burst_trace S hh.le hc p.K m
  have hf : sliceTime p m * cap m ^ 2 = p.t :=
    div_mul_cancel₀ _ (pow_ne_zero _ (cap_pos _).ne')
  rw [hf] at he
  apply lt_of_mul_lt_mul_left _ (Real.exp_pos ((p.K:ℝ)/2*S.card)).le
  refine lt_of_le_of_lt he ?_
  rw [amount_eq hh.le hc,← mul_assoc]
  apply mul_lt_mul_of_pos_right _ (part_pos ..)
  rw [mul_comm (Real.exp _),← div_lt_iff₀ (Real.exp_pos _),← Real.exp_sub,
    ← sub_mul,mul_comm _ (S.card:ℝ),Real.exp_nat_mul]
  exact pow_lt_pow_left₀ p.tail (Real.exp_pos _).le (card_pos.mpr hS).ne'

end QXY.Ray
