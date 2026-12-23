module

public import QXY.FilmTest
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Outside the grid compare the two sums to one common quadratic decay. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Mosaic

open QXY.Ray QXY.Pulse Real

variable {a b c d k l n i j r s : ℕ} {x y z t h u v q : ℝ}
variable {A B : List Dot} {o : Dot} {f g : Dot → ℝ}

def Dot.steep (o : Dot) := o.d*(256+o.r) ≥ 22400+o.d*o.p
def Dot.mild (o : Dot) := o.d*(256+o.r) ≤ 22400+o.d*o.p

theorem Dot.steep_le (ho : o.steep) : 14/10 ≤ o.damp*(16-o.center) := by
  have h : (22400:ℝ)+o.d*o.p ≤ o.d*(256+(o.r:ℝ)) := by exact_mod_cast ho
  unfold damp center Window.width; linarith

theorem Dot.mild_le (ho : o.mild) : o.damp*(16-o.center) ≤ 14/10 := by
  have h : o.d*(256+(o.r:ℝ)) ≤ (22400:ℝ)+o.d*o.p := by exact_mod_cast ho
  unfold damp center Window.width; linarith

def shadow (c x : ℝ) := exp (-(28/10)*(x-16)-c*(x-16)^2)

theorem Dot.steep_light (ho : o.steep) (hx : 16 ≤ x) (hc : q ≤ o.damp) :
    o.light x ≤ shadow q x*o.light 16 := by
  unfold light shadow
  rw [mul_left_comm,← exp_add]
  refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) o.mass_nn
  linarith only [mul_le_mul_of_nonneg_right (Dot.steep_le ho) (sub_nonneg.mpr hx),
    mul_le_mul_of_nonneg_right hc (sq_nonneg (x-16))]

theorem Dot.mild_light (ho : o.mild) (hx : 16 ≤ x) (hc : o.damp ≤ q) :
    shadow q x*o.light 16 ≤ o.light x := by
  unfold light shadow
  rw [mul_left_comm,← exp_add]
  refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) o.mass_nn
  linarith only [mul_le_mul_of_nonneg_right (Dot.mild_le ho) (sub_nonneg.mpr hx),
    mul_le_mul_of_nonneg_right hc (sq_nonneg (x-16))]

theorem outside (hx : 16 ≤ x) (hf : ∀ o, 0 ≤ f o) (hg : ∀ o, 0 ≤ g o)
    (h₁ : ∀ o ∈ A, f o ≠ 0 → o.steep ∧ q ≤ o.damp)
    (h₂ : ∀ o ∈ A, g o ≠ 0 → o.mild ∧ o.damp ≤ q)
    (h₃ : canvas A f 16 ≤ canvas A g 16) :
    canvas A f x ≤ canvas A g x := by
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left h₃ (show 0 ≤ shadow q x from (exp_pos _).le)).trans ?_)
  · unfold canvas collect; simp only [mul_sum]
    refine sum_le_sum fun i _ => ?_
    rcases eq_or_ne (f (A.get i)) 0 with h|h
    · rw [h,zero_mul,zero_mul,mul_zero]
    have hh := h₁ _ (List.get_mem ..) h
    rw [mul_left_comm (shadow ..)]
    exact mul_le_mul_of_nonneg_left (Dot.steep_light hh.1 hx hh.2) (hf _)
  unfold canvas collect; simp only [mul_sum]
  refine sum_le_sum fun i _ => ?_
  rcases eq_or_ne (g (A.get i)) 0 with h|h
  · rw [h,zero_mul,zero_mul,mul_zero]
  have hh := h₂ _ (List.get_mem ..) h
  rw [mul_left_comm (shadow ..)]
  exact mul_le_mul_of_nonneg_left (Dot.mild_light hh.1 hx hh.2) (hg _)

end QXY.Mosaic
