module

public import QXY.LogSpline
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Integer currents obtained by taking the difference of two nonnegative clock counts. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Ray

structure CountLaw (d : ℤ → ℝ) : Prop where
  summable : Summable d
  off : ∀ i < 0, d i = 0
  pos : ∀ i, 0 ≤ i → 0 < d i

variable {d : ℤ → ℝ}

theorem CountLaw.nn (h : CountLaw d) (i : ℤ) : 0 ≤ d i := by
  rcases lt_or_ge i 0 with h₁|h₁
  · rw [h.off i h₁]
  exact (h.pos i h₁).le

def pairWt (d : ℤ → ℝ) (j k : ℤ) := d (k+j) * d k

def difference (d : ℤ → ℝ) (j : ℤ) := ∑' k, pairWt d j k

theorem CountLaw.pair_nn (h : CountLaw d) (j k : ℤ) : 0 ≤ pairWt d j k :=
  mul_nonneg (h.nn _) (h.nn _)

theorem CountLaw.pair_sum (h : CountLaw d) (j : ℤ) :
    HasSum (pairWt d j) (difference d j) := by
  apply Summable.hasSum
  refine Summable.of_nonneg_of_le (h.pair_nn j) (fun i => ?_)
    (h.summable.mul_left (∑' k, d k))
  exact mul_le_mul_of_nonneg_right (h.summable.le_tsum _ fun k _ => h.nn k) (h.nn i)

theorem CountLaw.difference_pos (h : CountLaw d) (j : ℤ) : 0 < difference d j := by
  let k := max 0 (-j)
  have hk : 0 ≤ k := le_max_left ..
  have hh : 0 ≤ k+j := by unfold k; omega
  exact lt_of_lt_of_le (mul_pos (h.pos _ hh) (h.pos _ hk))
    ((h.pair_sum j).summable.le_tsum k fun i _ => h.pair_nn j i)

theorem diff_even (d : ℤ → ℝ) (j : ℤ) : difference d (-j) = difference d j := by
  rw [difference,difference,← (Equiv.addRight j).tsum_eq (pairWt d (-j))]
  refine tsum_congr fun i => ?_
  simp only [pairWt,Equiv.coe_addRight,add_neg_cancel_right,mul_comm]

theorem CountLaw.diff_summable (h : CountLaw d) : Summable (difference d) := by
  have hs := h.summable.mul_of_nonneg h.summable h.nn h.nn
  let f : ℤ × ℤ → ℤ × ℤ := fun p => (p.2 + p.1,p.2)
  have hi : Function.Injective f := by
    rintro ⟨a,b⟩ ⟨c,d⟩ he
    simp only [f, Prod.mk.injEq] at he
    ext <;> simp only <;> omega
  exact (hs.comp_injective hi).prod

theorem twice_le {x a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : x^2 ≤ a*b) (r s : ℝ) :
    2*r*s*x ≤ r^2*a + s^2*b := by
  have h₁ : (2*r*s*x)^2 ≤ (r^2*a + s^2*b)^2 := by
    nlinarith [mul_le_mul_of_nonneg_left h (sq_nonneg (2*r*s)), sq_nonneg (r^2*a-s^2*b)]
  exact le_of_sq_le_sq h₁ (by positivity)

theorem sum_cauchy {I : Type} {x a b : I → ℝ} {X A B : ℝ}
    (hx : HasSum x X) (ha : HasSum a A) (hb : HasSum b B) (hn : 0 < B)
    (h₁ : ∀ i, 0 ≤ a i) (h₂ : ∀ i, 0 ≤ b i) (h : ∀ i, x i^2 ≤ a i*b i) :
    X^2 ≤ A*B := by
  have ht := hasSum_le (fun i => twice_le (h₁ i) (h₂ i) (h i) B X)
    (hx.mul_left (2*B*X)) ((ha.mul_left (B^2)).add (hb.mul_left (X^2)))
  exact le_of_mul_le_mul_left (by linarith) hn

def Broad (d : ℤ → ℝ) :=
  ∀ u : ℤ, 0 ≤ u →
    d u ^ 2 ≤ (1+softness) * (d (u-1) * d (u+1)) ∨
    ∀ v, 0 ≤ v → v ≤ u → d u*d v ≤ softness * (d (u+1)*d (v+1))

end QXY.Ray
