module

public import QXY.LossPrices
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Separate bounds for incoming, outgoing and individual clocks and for the average compensator. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Mark

open QXY.Ray QXY.Rough QXY.Polar
variable {m n : ℕ} {σ τ : State m n} {x : Site n} {c : ℝ} {u : List (Arc n)}

theorem spent_set (A : Finset (Arc n)) (r : ℝ) :
    Polar.spent (span m) c x (rateOn A r) false σ τ u =
      r * ((∑ v ∈ A, Ray.frequency v u : ℕ) : ℝ) - 12 * (A.card * (Real.exp r - 1)) := by
  rw [Polar.spent,readingCost,overhead,span_paid,
    ← sum_subset (subset_univ A) (fun v _ hv => by simp [rateOn,hv]),
    ← sum_subset (subset_univ A) (fun v _ hv => by simp [rateOn,hv])]
  simp only [Bool.false_eq_true,ite_false,add_zero,Nat.cast_sum,mul_sum (a := r)]
  congr 1
  · exact sum_congr rfl fun v hv => by rw [rateOn,ite_eq_left hv]
  congr 1
  rw [← nsmul_eq_mul,← sum_const]
  exact sum_congr rfl fun v hv => by rw [rateOn,ite_eq_left hv]

theorem spent_added (A : Finset (Arc n)) (r : ℝ) :
    Polar.spent (span m) c x (rateOn A r) true σ τ u =
      r * ((∑ v ∈ A, Ray.frequency v u : ℕ) : ℝ) - 12 * (A.card * (Real.exp r - 1)) +
      Polar.measuredPair (span m) c σ τ x := by
  rw [← spent_set (m:=m) (c:=c) (x:=x) (σ:=σ) (τ:=τ)]
  simp only [Polar.spent,ite_true,Bool.false_eq_true,ite_false]
  ring

theorem reach_square (σ τ : State m n) (x : Site n) :
    (reach σ τ x)^2 ≤ 2*averageSq σ τ x := by
  unfold reach averageSq
  rcases le_total |mz (σ x)| |mz (τ x)| with h|h
  · rw [max_eq_right h,sq_abs]
    linarith [sq_nonneg (mz (σ x))]
  rw [max_eq_left h,sq_abs]
  linarith [sq_nonneg (mz (τ x))]

theorem meter_reach (hi : InsideMeter σ τ x) (hc : 999*span m ≤ c) :
    7/25*reach σ τ x - 14/325*cap m - 294/100 ≤ Polar.measuredPair (span m) c σ τ x := by
  refine le_trans ?_ (observed_lower hi.2.1 hi.2.2 (span_pos _) hc)
  have hp := cap_pos m
  rw [sub_le_sub_iff_right,← mul_div_assoc,le_div_iff₀ hp]
  linarith only [reach_square σ τ x,sq_nonneg (13*reach σ τ x - 4*cap m)]

theorem earn_half (hm : Tall m) (hi : InsideMeter σ τ x) (hc : 999*span m ≤ c)
    (b : Bool) (ha : slack σ τ x < (directed x b u:ℝ)) :
    104/5 ≤ Polar.spent (span m) c x (rateOn (half x b) (7/25)) true σ τ u := by
  have he : Real.exp (7/25) ≤ 1324/1000 :=
    Field.exp_fence (k := 128) (by decide) (by norm_num) (by norm_num) (by norm_num)
  rw [spent_added,half_card,← directed]
  push_cast
  unfold Tall at hm
  unfold slack at ha
  linarith only [ha,hm,he,meter_reach hi hc]

theorem earn_one (a : ↥(near x)) (ha : 42 < Ray.frequency a.val u) :
    23 ≤ Polar.spent (span m) c x (rateOn {a.val} (5/4)) false σ τ u := by
  have hh : (43:ℝ) ≤ Ray.frequency a.val u := by exact_mod_cast ha
  have he : Real.exp (5/4) ≤ 71/20 :=
    Field.exp_fence (k := 128) (by decide) (by norm_num) (by norm_num) (by norm_num)
  rw [spent_set,card_singleton,sum_singleton,Nat.cast_one]
  linarith

theorem earn_debt (hm : Tall m) (hi : InsideMeter σ τ x) (hc : 999*span m ≤ c) :
    2*lossAt σ τ x (localCount x u) ≤ 2*(1/2^29) *
      Real.exp (Polar.spent (span m) c x (rateOn (near x) (Real.log (1+9/20))) true σ τ u) := by
  have ht : ((near x).card:ℝ) ≤ 8 := by exact_mod_cast near_card x
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left (hi.bill hm (span_pos _) hc ?_) (by norm_num)
  rw [spent_added,← localCount,Real.exp_log (by norm_num : (0:ℝ)<1+9/20)]
  linarith

end QXY.Mark
