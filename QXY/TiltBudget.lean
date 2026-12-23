module

public import QXY.AgmonRow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Using the tilted kinetic estimate as a bound on an exponential magnetization moment. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Rough

open Matrix NormedSpace QXY.Ray

variable {I : Type} [Fintype I] [DecidableEq I] {A : Matrix I I ℝ} {f : I → ℝ}
  {t u b r : ℝ}

omit [DecidableEq I] in
theorem moment_to_exp (b : ℝ) {p : I → ℝ} (hp : ∀ i, 0 ≤ p i)
    (h : ∑ i, Real.exp (f i) * p i * (f i-b) ≤ 0) :
    ∑ i, Real.exp (f i) * p i ≤ Real.exp b * ∑ i, p i := by
  have hh : (∑ i, Real.exp (f i)*p i) -
      (∑ i, Real.exp (f i)*p i*(f i-b)) ≤ Real.exp b * ∑ i, p i := by
    rw [← sum_sub_distrib,mul_sum]
    refine sum_le_sum fun i _ => ?_
    have he := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (b-f i))
      (mul_nonneg (Real.exp_pos (f i)).le (hp i))
    rw [mul_right_comm _ _ (Real.exp (b-f i)),show Real.exp (f i) * Real.exp (b-f i) = Real.exp b by
      rw [← Real.exp_add,add_sub_cancel]] at he
    linarith only [he]
  linarith

theorem moment_criterion (ha : A.IsSymm) (hn : PositiveEntries A) (ht : 0 < t) (hu : 0 < u)
    (hr : ∀ i, boost A f i ≤ r-u*(f i-b))
    (h : Real.exp (r*t)*(diagonal (Real.exp ∘ f)).trace ≤ (exp (t • A)).trace)
    (hf : ∀ i, 0 ≤ f i) (hp : ∀ i, 0 ≤ exp (t • A) i i) :
    (∑ i, Real.exp (f i) * exp (t • A) i i) ≤ Real.exp b * (exp (t • A)).trace := by
  let w i := Real.exp (f i) * exp (t • A) i i
  have he : (exp (t • A) * diagonal (Real.exp ∘ f)).trace = ∑ i, w i := by
    simp only [trace,diag_apply,mul_diagonal,w,Function.comp_apply,mul_comm]
  have ht' : (exp (t • A)).trace ≤ (exp (t • A) * diagonal (Real.exp ∘ f)).trace := by
    rw [he]
    exact sum_le_sum fun i _ => le_mul_of_one_le_left (hp _) (Real.one_le_exp (hf i))
  have hg := (slope_energy ha (fun i => (Real.exp_pos _).le) ht (h.trans ht')).trans
    (boost_upper ha hn t f)
  dsimp only [Function.comp_def] at he
  rw [he] at hg
  have he' := hg.trans (sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_left (hr i) (show 0 ≤ w i from mul_nonneg (Real.exp_pos _).le (hp i)))
  have hs : r*(∑ i, w i) ≤ r*(∑ i, w i)-u*∑ i, w i * (f i-b) := by
    refine he'.trans_eq ?_
    rw [mul_sum,mul_sum,← sum_sub_distrib]
    exact sum_congr rfl fun _ _ => by unfold w; ring
  exact moment_to_exp b hp (nonpos_of_mul_nonpos_right (by linarith only [hs] :
    u * (∑ i, w i*(f i-b)) ≤ 0) hu)

end QXY.Rough
