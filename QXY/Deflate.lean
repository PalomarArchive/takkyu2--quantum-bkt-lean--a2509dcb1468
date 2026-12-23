module

public import QXY.PolarPath
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Sum the clock weights at a polar start, paying for clocks near crowded sites. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Ray

variable {n m d : ℕ} {p : Settings}

theorem arc_count (n : ℕ) : (Fintype.card (Arc n):ℝ) = 4*vol n := by
  rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_bool,vol]
  push_cast
  ring

theorem poisson_total (t : ℝ) : HasSum (poisson t) (Real.exp t) := by
  rw [Real.exp_eq_exp_ℝ]
  refine (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) t).congr_fun fun k => ?_
  rw [poisson,smul_eq_mul,div_eq_inv_mul]

theorem clock_total {t : ℝ} (h : 0 ≤ t) (d : ℕ) : HasSum (clock (d := d) t) (Real.exp t) := by
  rw [← (poisson_total t).tsum_eq]; exact clock_series h d

theorem law_total (p : Settings) (d n : ℕ) :
    HasSum (law (d := d) (I := Arc n) p.t) (Real.exp (4*p.t*vol n)) := by
  have h : expense p n = Real.exp (4*p.t*vol n) := by
    rw [expense,(poisson_total p.t).tsum_eq,← Real.exp_nat_mul,arc_count]
    ring_nf
  rw [← h]; exact law_expense p n d

def coldSpeed (B : Finset (Site n)) (a : Arc n) :=
  reduction B a * Real.exp (bit (a ∈ incident B))

theorem cold_pos (B : Finset (Site n)) (a : Arc n) : 0 < coldSpeed B a := by
  unfold coldSpeed reduction
  split <;> positivity

theorem cold_sum (B : Finset (Site n)) :
    (∑ a, coldSpeed B a) ≤ 16/5 * vol n + 24*(B.card:ℝ) := by
  have he (a : Arc n) : coldSpeed B a ≤ 4/5 + if a ∈ incident B then 3 else 0 := by
    rw [coldSpeed,reduction]
    by_cases ha : a ∈ incident B
    · rw [ite_eq_left ha,ite_eq_left ha,bit_true ha,one_mul]
      have hg := Real.exp_le_two_add_div_two_sub (by norm_num : (0:ℝ) ≤ 1) (by norm_num)
      norm_num at hg ⊢
      linarith
    rw [ite_eq_right ha,ite_eq_right ha,bit_false ha,Real.exp_zero,mul_one,add_zero]
  refine (sum_le_sum (fun a _ => he a)).trans ?_
  rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,arc_count,sum_ite_mem,
    univ_inter,sum_const,nsmul_eq_mul]
  have hh : ((incident B).card:ℝ) ≤ 8*B.card := by exact_mod_cast incident_card B
  linarith

def chilled (p : Settings) (B : Finset (Site n)) (s : Script n d) :=
  Real.exp (-(p.K:ℝ)/2*B.card) * ∏ a, clock (p.t*coldSpeed B a) (s a)

theorem chilled_nn (p : Settings) (B : Finset (Site n)) (s : Script n d) :
    0 ≤ chilled p B s :=
  mul_nonneg (Real.exp_pos _).le (prod_nonneg fun a _ =>
    clock_nn (mul_pos p.positive (cold_pos B a)).le _)

theorem chilled_sum (p : Settings) (B : Finset (Site n)) (d : ℕ) :
    HasSum (chilled (d := d) p B)
      (Real.exp (-(p.K:ℝ)/2*B.card + p.t*∑ a, coldSpeed B a)) := by
  rw [Real.exp_add,mul_sum,Real.exp_sum]
  exact (series_product (D := fun _ => Slot d)
    (w := fun a => clock (p.t*coldSpeed B a))
    (fun a => clock_total (mul_pos p.positive (cold_pos B a)).le d)
    (fun a => clock_nn (mul_pos p.positive (cold_pos B a)).le)).mul_left _

theorem chilled_le (p : Settings) (B : Finset (Site n)) (d : ℕ) :
    (∑' s : Script n d, chilled p B s) ≤ Real.exp (16/5*p.t*vol n) := by
  rw [(chilled_sum p B d).tsum_eq, Real.exp_le_exp]
  have ht : 24*p.t - p.K/2 ≤ 0 :=
    Real.exp_le_exp.mp ((p.tail.le.trans tiny_le).trans_eq Real.exp_zero.symm)
  have hh := mul_nonpos_of_nonpos_of_nonneg ht (Nat.cast_nonneg (α := ℝ) B.card)
  linarith [mul_le_mul_of_nonneg_left (cold_sum B) p.positive.le]

end QXY.Ray
