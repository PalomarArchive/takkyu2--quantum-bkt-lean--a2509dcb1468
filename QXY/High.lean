module

public import QXY.Witness
public import QXY.Variance
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Uniform exponential phase for the same fixed Hamiltonian, all integer sides. -/

@[expose] public section
noncomputable section

open Classical Finset Matrix Filter Topology

namespace QXY

variable {m n : ℕ} {J β : ℝ}

theorem one_bound (I : Type) [Fintype I] [DecidableEq I] :
    Bound (1 : Matrix I I ℝ) 1 := by
  refine ⟨positive_one, fun i => ?_, fun i => ?_⟩ <;> simp [Matrix.one_apply]

theorem high_G (hJ : 0 ≤ J) (hβ : 0 ≤ β) (h : β * J * cap m ^ 2 ≤ 1/32) (x : Site n) :
    G m J β x ≤ 2 * cap m ^ 2 * (1 / 2 : ℝ) ^ R x := by
  have ht (u : List (Arc n)) (hu : 0 < bare (β*J) (pair m 0 x) u) :
      (chain m u * pair m 0 x).trace ≠ 0 := by
    intro e
    simp [bare, wt, e] at hu
  have e := counting hJ hβ h (pair_bound m 0 x) (sq_nonneg _) zero_le_one
    (follow (0 : Site n) (R x)) (follow_length _) (fun _ _ => 0) (fun _ => flux_zero n)
    (bare_sum J β (pair m 0 x)) (by
      intro u hu
      obtain ⟨d,hd,he⟩ := open_code x u (ht u hu)
      exact ⟨d,hd,he,by simp [fieldSum]⟩)
  rw [card_code, Nat.cast_pow, Nat.cast_ofNat] at e
  rw [G, div_le_iff₀ (Z_pos hJ hβ m n)]
  refine e.trans_eq ?_
  rw [mul_right_comm, ← mul_pow, show (4:ℝ)*(1/8) = 1/2 by norm_num]
  ring

theorem high_U (hJ : 0 ≤ J) (hβ : 0 ≤ β) (h : β * J * cap m ^ 2 ≤ 1/32)
    (n : ℕ) (i : Bool) :
    U m n J β i ≤ 16 * (side n : ℝ)^2 * (1 / 2 : ℝ) ^ side n := by
  let v (p : (Site n × Code (side n)) × Bool) := follow p.1.1 (side n) p.1.2
  have h₁ (u : List (Arc n)) (hu : 0 < moment m (β*J) i u) :
      (chain m u).trace ≠ 0 ∧ wind i u ≠ 0 := by
    constructor
    · intro e; simp [moment, closed, bare, wt, e] at hu
    · intro e; simp [moment, e] at hu
  have e := counting hJ hβ h (one_bound (State m n)) zero_le_one (by norm_num : (0:ℝ) ≤ 4)
    v (fun p => follow_length _ _) (fun p => uniformFlux i p.2) (fun _ => uniform_small ..)
    (moment_sum (mul_nonneg hβ hJ) m n i) (by
      intro u hu
      obtain ⟨ht,hw⟩ := h₁ u hu
      obtain ⟨p,hp,he⟩ := closed_code i u ht hw
      obtain ⟨b,hb⟩ := field_select i u (fun f => closed_transfer f ht)
      refine ⟨(p,b),hp,he,?_⟩
      change _ ≤ 4 * (closed m (β*J) u * Real.exp (fieldSum (uniformFlux i b) u))
      rw [moment, hb, mul_left_comm]
      exact mul_le_mul_of_nonneg_left (sq_exp _) (closed_nn (mul_nonneg hβ hJ) m u))
  rw [Fintype.card_prod, Fintype.card_prod, card_code, card_site, Fintype.card_bool] at e
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at e
  apply le_of_mul_le_mul_right _ (Z_pos hJ hβ m n)
  refine e.trans_eq ?_
  rw [show (1/2 : ℝ) = 4 * (1/8) by norm_num, mul_pow (4:ℝ)]
  ring

theorem geometric_zero (r : ℝ) (hr : 0 ≤ r) (hr' : r < 1) (C : ℝ) :
    Tendsto (fun n => C * (side n : ℝ)^2 * r ^ side n) atTop (𝓝 0) := by
  have he := ((tendsto_pow_const_mul_const_pow_of_lt_one 2 hr hr').comp
    (tendsto_add_atTop_nat 4)).const_mul C
  simpa only [side, Function.comp_def, mul_assoc, mul_zero] using he

theorem high_vanish (hJ : 0 ≤ J) (hβ : 0 ≤ β) (h : β * J * cap m ^ 2 ≤ 1/32) (i : Bool) :
    Tendsto (fun n => U m n J β i) atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (geometric_zero (1/2) (by norm_num) (by norm_num) 16)
    (fun n => U_nonneg hJ hβ m n i) (fun n => high_U hJ hβ h n i)

theorem half_exp (k : ℕ) : (1 / 2 : ℝ) ^ k = Real.exp (-Real.log 2 * k) := by
  rw [mul_comm, Real.exp_nat_mul, Real.exp_neg, Real.exp_log (by norm_num), one_div]

theorem high_interval (m : ℕ) {J : ℝ} (hJ : 0 < J) :
    ∃ β₀ : ℝ, 0 < β₀ ∧ ∀ β : ℝ, 0 < β → β ≤ β₀ → β * J * cap m ^ 2 ≤ 1/32 := by
  have ht := mul_pos hJ (pow_pos (cap_pos m) 2)
  refine ⟨(1/32)/(J * cap m ^ 2),by positivity, fun β _ hβ => ?_⟩
  rw [mul_assoc]
  exact (le_div_iff₀ ht).mp hβ

end QXY
