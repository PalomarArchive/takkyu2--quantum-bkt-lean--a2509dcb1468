module

public import QXY.EndStrip
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Match the ordered-path lower bound to the long-tail certificate without losing any weights to negative coefficients. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Polar

open QXY.Mark

variable {I : Type} {F : Mark.Field I} {S T : Finset I} {e t : I → ℝ}

theorem enough_blocks {k : ℕ} (hk : 870 ≤ k) :
    endLimit k ≤ (7/12:ℝ)^k * (firstBlocks^50 * firstBlocks^50) := by
  have h : (3/4:ℝ)^87 ≤ (7/12:ℝ)^87 * firstBlocks^10 := by norm_num [firstBlocks]
  have he := pow_le_pow_left₀ (by positivity) h 10
  rw [mul_pow,← pow_mul,← pow_mul,← pow_mul] at he
  change (3/4:ℝ)^870 ≤ (7/12:ℝ)^870 * firstBlocks^100 at he
  rw [endLimit,← pow_add,show 50+50=100 by rfl]
  refine (mul_le_mul_of_nonneg_right he (by positivity)).trans_eq ?_
  rw [mul_right_comm,← pow_add,Nat.add_sub_of_le hk]

structure Ends (F : Mark.Field I) (S : Finset I) (e : I → ℝ) : Prop where
  left : |F.c-F.h*totalSign e S| ≤ 27/100
  right : |F.c+F.h*totalSign e S| ≤ 27/100

theorem Calibrated.long_weight (h : Calibrated F) (a : Chronology F S t e)
    (he : Ends F S e) (hs : 870 ≤ S.card) (hx : ∀ i ∈ S, |F.atHop i S| ≤ 81/100) :
    endLimit S.card ≤ F.weight S := by
  have hb : 350 ≤ S.card := by omega
  have ha : (∏ i ∈ S, supplement (nextSet t S i).card) = firstBlocks^50 := by
    simp_rw [next_eq]
    rw [rank_prod a.rewind.ht,supplement_product hb]
  have hr : |F.c-F.h*totalSign (-e) S| ≤ 27/100 := by
    simpa only [totalSign,Pi.neg_apply,sum_neg_distrib,mul_neg,sub_neg_eq_add] using he.right
  refine (enough_blocks hs).trans ?_
  have hp := (rank_prod a.ht supplement).trans (supplement_product hb)
  rw [← congrArg₂ (· * ·) hp ha,← prod_mul_distrib,← prod_const,← prod_mul_distrib]
  refine prod_le_prod₀ (fun i _ => mul_nonneg (by norm_num)
    (mul_nonneg (supplement_nn _) (supplement_nn _))) ?_
  intro i hi
  have hn := rank_size a.ht hi
  by_cases hj : 350 ≤ (nextSet t S i).card
  · rw [supplement_one hj,mul_one]
    exact supplement_bound (hx i hi) (a.near_end h.2 he.left hi)
  rw [supplement_one (show 350 ≤ (prior t S i).card by omega),one_mul,next_eq]
  exact supplement_bound (hx i hi) (a.rewind.near_end h.2 hr hi)

theorem Calibrated.all_sizes (h : Calibrated F) (a : Chronology F S t e)
    (he : Ends F S e) (hx : ∀ i ∈ S, |F.atHop i S| ≤ 81/100) : cut F S ≤ F.weight S := by
  rcases le_total S.card 870 with hs|hs
  · exact h.pays a hs
  exact (h.tail a hs).trans (h.long_weight a he hs hx)

end QXY.Polar
