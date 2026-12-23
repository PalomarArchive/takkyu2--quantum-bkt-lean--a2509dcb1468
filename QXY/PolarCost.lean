module

public import QXY.Deflate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The entropy of the possible sets of crowded sites fits inside the polar energy gap. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Ray

variable {n m d : ℕ} {p : Settings}

theorem cold_clock (p : Settings) (B : Finset (Site n)) (a : Arc n) (r : Slot d) :
    clock (p.t*coldSpeed B a) r =
      clock p.t r * reduction B a ^ r.1 *
        Real.exp (if a ∈ incident B then (r.1:ℝ) else 0) := by
  rw [clock,clock,poisson,poisson,coldSpeed,mul_pow,mul_pow,← Real.exp_nat_mul]
  by_cases h : a ∈ incident B
  · rw [ite_eq_left h,bit_true h,mul_one]; ring
  rw [ite_eq_right h,bit_false h,mul_zero]
  ring

theorem chilled_identity (p : Settings) (B : Finset (Site n)) (s : Script n d) :
    chilled p B s =
      Real.exp (loadOn B (reading s) - p.K/2*B.card) *
        (law p.t s * ∏ a, reduction B a ^ counts s a) := by
  have hg : (∑ a, if a ∈ incident B then ((s a).1:ℝ) else 0) = loadOn B (reading s) := by
    rw [sum_ite_mem,univ_inter,loadOn]
    simp only [frequency_reading]
  simp only [chilled,cold_clock,prod_mul_distrib,← Real.exp_sum,hg,counts,law,
    sub_eq_add_neg,Real.exp_add,neg_div,neg_mul]
  ring

theorem cold_payment (hl : Large p m) {σ : State m n} (hσ : AllFar σ) (s : Script n d) :
    law p.t s * (∑ τ, physical σ τ s) ≤ ∑ B, chilled p B s := by
  refine le_trans ?_ (single_le_sum (f := fun B => chilled p B s)
    (fun B _ => chilled_nn ..) (mem_univ (busy p s)))
  have hh : ∀ x ∈ busy p s, Crowded p.K (reading s) x := by
    intro x hx
    simpa only [Crowded,frequency_reading,Few] using (mem_filter.mp hx).2
  rw [chilled_identity]
  refine (mul_le_mul_of_nonneg_left (polar_bound hl hσ s)
    ((law_weight p.positive.le d).nn s)).trans (le_mul_of_one_le_left ?_ ?_)
  · refine mul_nonneg ((law_weight p.positive.le d).nn s) (prod_nonneg fun a _ => ?_)
    unfold reduction; split <;> positivity
  exact Real.one_le_exp_iff.mpr (sub_nonneg.mpr (crowded_load hh))

theorem masks_paid (p : Settings) (d n : ℕ) :
    (∑' s : Script n d, ∑ B, chilled p B s) ≤ Real.exp (33/10*p.t*vol n) := by
  rw [Summable.tsum_finsetSum (f := fun B s => chilled p B s)
    (fun B _ => (chilled_sum p B d).summable)]
  refine (sum_le_sum (fun B _ => chilled_le p B d)).trans ?_
  rw [sum_const,card_univ,Fintype.card_finset,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat]
  have he : (2:ℝ) ≤ Real.exp (p.t/10) := by
    linarith [strength p,Real.add_one_le_exp (p.t/10)]
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) he _)
    (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_nat_mul,← Real.exp_add,vol]
  exact le_of_eq (congrArg Real.exp (by ring))

end QXY.Ray
