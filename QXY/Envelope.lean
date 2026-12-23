module

public import QXY.Pixel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A real exponential moment controls the fractional grid error through a tangent line. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Pulse

open QXY.Ray QXY.Rough Real
variable {I K : Type} [Fintype I] [DecidableEq I] [Fintype K] {d : ℕ}

namespace Pixel

variable (P : Pixel K) {t : I → ℝ} {b a q E D H c : ℝ}

def Controls (H c : ℝ) := ∀ x h, |h| ≤ H →
  P.moment x h ≤ Real.exp (h^2*c)*P.weight x

theorem product_cap (ht : energy t ≤ E)
    (he : ∀ i, |b*t i| ≤ H) (hc : 0 ≤ c) (hp : P.Controls H c) (x : I → ℝ) :
    (∏ i, P.moment (x i) (b*t i)) ≤ Real.exp (b^2*c*E)*(P.tensor I).w x := by
  refine (prod_le_prod₀ (fun _ _ => P.moment_nn ..) (fun i _ => hp _ _ (he i))).trans ?_
  rw [prod_mul_distrib,← Real.exp_sum,tensor_eq]
  refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (prod_nonneg fun _ _ =>
    (P.weight_pos _).le)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left ht (by positivity))
  rw [energy,mul_sum]
  exact sum_le_sum fun i _ => by ring_nf; exact le_rfl

theorem test (ht : energy t ≤ E) (hb : t ≠ 0)
    (he : ∀ i, |b*t i| ≤ H) (hc : 0 ≤ c) (hp : P.Controls H c) :
    (P.tensor I).Tested t (Real.exp (-2*π*b+b^2*c*E)) := by
  intro x
  rw [Real.exp_add,mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (P.product_cap ht he hc hp x)
    (Real.exp_pos _).le)
  rw [← tensor_moment,mul_sum]
  refine sum_le_sum fun j _ => ?_
  rw [← mul_assoc (Real.exp _)]
  exact mul_le_mul_of_nonneg_right (tangent_recoil ((P.tensor I).cost hb j) b)
    (mul_nonneg ((P.tensor I).nn _) (Real.exp_pos _).le)

def Bounded (D : ℝ) := ∀ k, P.δ k ≤ D

theorem bound (ht : energy t ≤ E) (he : 0 ≤ D) (hd : P.Bounded D) (j : I → K) :
    measure ((P.tensor I).δ j) t ≤ D*E := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left ht he)
  rw [energy,mul_sum]
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hd _) (sq_nonneg _)

theorem recoil_bound (ht : energy t ≤ E) (hb : t ≠ 0)
    (he : 0 ≤ D) (hd : P.Bounded D) (hr : recoil (D*E) ≤ q) (j : I → K) :
    recoil (measure ((P.tensor I).δ j) t) ≤ q := by
  refine le_trans (Real.exp_le_exp.mpr ?_) hr
  exact mul_le_mul_of_nonpos_left (div_le_div_of_nonneg_left pi_pos.le
    ((P.tensor I).cost hb j) (P.bound ht he hd j)) (neg_nonpos.mpr pi_pos.le)

end Pixel

end QXY.Pulse
