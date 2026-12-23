module

public import QXY.InteriorMeter
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Superpose two sets of bond rates and account for any overlap. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Weave

open QXY.Ray QXY.Rough QXY.Mark QXY.Polar QXY.Cascade QXY.Mosaic

variable {m n d : ℕ} {σ τ : State m n} {x : Site n} {a : Arc n} {b : Bool}
variable {s t : Frame n d} {u : Event (TypeArc n)} {E A : Finset (Moment n)} {j k l : ℕ}
variable {w : List (Arc n)} {c : ℝ}

open Real
variable {A₀ B₀ : Finset (Arc n)} {r t₀ : ℝ}

theorem rate_sum (A₀ : Finset (Arc n)) (r : ℝ) (w : List (Arc n)) :
    readingCost (rateOn A₀ r) w = r*((∑ v ∈ A₀, Ray.frequency v w:ℕ):ℝ) := by
  rw [readingCost,← sum_subset (subset_univ A₀) (fun v _ hv => by simp [rateOn,hv]),
    Nat.cast_sum,mul_sum]
  exact sum_congr rfl fun v hv => by rw [rateOn,ite_eq_left hv]

theorem rate_cost (A₀ : Finset (Arc n)) (r : ℝ) :
    overhead (rateOn A₀ r) = A₀.card * (exp r-1) := by
  rw [overhead,← sum_subset (subset_univ A₀) (fun v _ hv => by simp [rateOn,hv]),
    ← nsmul_eq_mul,← sum_const]
  exact sum_congr rfl fun v hv => by rw [rateOn,ite_eq_left hv]

theorem layer_cost (A₀ B₀ : Finset (Arc n)) (hr : 0 ≤ r) (ht : 0 ≤ t₀) :
    overhead (rateOn A₀ r + rateOn B₀ t₀) ≤
      A₀.card * (exp r-1) + B₀.card * (exp (r+t₀)-exp r) := by
  rw [← rate_cost,exp_add,show exp r*exp t₀-exp r=exp r*(exp t₀-1) by ring,
    mul_left_comm (B₀.card:ℝ),← rate_cost,overhead,overhead,overhead,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun a _ => ?_
  have he : rateOn A₀ r a ≤ r := by unfold rateOn; split <;> first | assumption | exact le_rfl
  have hh : 0 ≤ rateOn B₀ t₀ a := by unfold rateOn; split <;> first | assumption | exact le_rfl
  rw [Pi.add_apply,exp_add]
  linarith only [mul_le_mul_of_nonneg_right (exp_le_exp.mpr he)
    (sub_nonneg.mpr (one_le_exp hh))]

theorem layer_bound (A₀ B₀ : Finset (Arc n)) (hr : 0 ≤ r) (ht : 0 ≤ t₀) :
    r*((∑ a ∈ A₀, Ray.frequency a w:ℕ):ℝ) + t₀*((∑ a ∈ B₀, Ray.frequency a w:ℕ):ℝ)
    + Polar.measuredPair (duration m) c σ τ x -
      61/10 * (A₀.card * (exp r-1) + B₀.card * (exp (r+t₀)-exp r)) ≤
      Polar.spent (duration m) c x (rateOn A₀ r + rateOn B₀ t₀) true σ τ w := by
  rw [Polar.spent,clock_size,ite_eq_left rfl,← rate_sum,← rate_sum,readingCost,readingCost,readingCost]
  simp only [Pi.add_apply,add_mul,sum_add_distrib]
  exact sub_le_sub_left (mul_le_mul_of_nonneg_left (layer_cost _ _ hr ht) (by norm_num)) _

end QXY.Weave
