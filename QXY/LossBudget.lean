module

public import QXY.SlopePlan
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! An exponential bound on the discarded share for a variable cutoff and tilt. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Polar

open QXY.Mark

structure Fund (P : Budget) where
  u : ℝ
  β : ℝ
  d : ℝ
  η : ℝ
  v : ℝ
  C : ℝ
  blank : 0 ≤ u
  value : 0 ≤ β
  lower : 0 ≤ d
  upper : d ≤ 1
  hold : d*(u+β) ≤ u
  tilt : 0 ≤ η
  marked : 0 ≤ v
  start : 0 < C
  backs : C ≤ ((P.K+1).choose P.r:ℝ)*v^P.r
  risk : (1-d)*v ≤ η
  stand : 1+v ≤ (1+η)^2

variable {P : Budget} {v : ℝ} {j b : ℕ}

theorem binomial_term (h : 0 ≤ v) (j r : ℕ) :
    (j.choose r:ℝ)*v^r ≤ (1+v)^j := by
  rcases lt_or_ge j r with h|h
  · rw [Nat.choose_eq_zero_of_lt h,Nat.cast_zero,zero_mul]
    positivity
  rw [add_comm,add_pow]
  simp only [one_pow,mul_one]
  rw [mul_comm]
  exact single_le_sum (f:=fun i => v^i*j.choose i) (fun i _ => by positivity)
    (mem_range.mpr (Nat.lt_succ_of_le h))

namespace Fund
variable (H : Fund P)

def bill (b j : ℕ) := (1+H.η)^b * (1+H.v)^j / H.C

def income (b j : ℕ) := max 0 (1-H.bill b j)

theorem end_paid (j : ℕ) : H.income 0 j ≤ P.weight j := by
  refine max_le_max le_rfl (sub_le_sub_left ?_ _)
  rw [err_top (P.order.trans P.fit),bill,pow_zero,one_mul]
  have hc : (0:ℝ) < (P.K+1).choose P.r := by exact_mod_cast Nat.choose_pos P.order
  rw [div_le_div_iff₀ hc H.start]
  refine (mul_le_mul_of_nonneg_left H.backs (Nat.cast_nonneg _)).trans ?_
  rw [mul_left_comm,mul_comm _ ((P.K+1).choose P.r:ℝ)]
  exact mul_le_mul_of_nonneg_left (binomial_term H.marked j P.r) hc.le

theorem stops (h : P.W < ((j:ℝ)+1)*P.y+b) : H.income (b+1) j = 0 := by
  have ht : 2*(P.K+1) ≤ b+1+2*j := by
    have hh : 0 < P.y := by linarith [P.slope]
    have h₁ := mul_le_mul_of_nonneg_right P.slope
      (show 0 ≤ (b:ℝ)+1 by positivity)
    have : (2:ℝ)*(P.K+1) ≤ b+1+2*(j:ℝ) := by
      apply le_of_mul_le_mul_left _ hh
      linarith only [h,P.body,h₁]
    exact_mod_cast this
  apply max_eq_left
  rw [sub_nonpos,bill,one_le_div H.start]
  have hv := H.tilt
  have hw := H.marked
  refine (H.backs.trans (binomial_term hw ..)).trans ?_
  apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) (by positivity)
  rw [mul_pow,← pow_mul _ (b+1),Nat.mul_comm (b+1),pow_mul _ 2,← pow_mul _ j,
    ← pow_mul _ (P.K+1)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) H.stand (b+1)) (by positivity))
  rw [← pow_add,Nat.mul_comm (P.K+1),Nat.mul_comm j]
  exact pow_le_pow_right₀ (by linarith) ht

theorem renewal (b j : ℕ) :
    H.income (b+1) j ≤ H.income b j ∧ H.income (b+1) j ≤
      H.d*H.income b j+(1-H.d)*H.income b (j+1) := by
  have ha : H.bill (b+1) j = (1+H.η)*H.bill b j := by rw [bill,pow_succ,bill]; ring
  have hb : H.bill b (j+1) = (1+H.v)*H.bill b j := by rw [bill,pow_succ,bill]; ring
  have hp : 0 ≤ H.bill b j := by
    have := H.tilt; have := H.marked; have := H.start
    unfold bill; positivity
  have ht (k : ℕ) : 0 ≤ H.income b k := le_max_left ..
  have hu (k : ℕ) : 1 - H.bill b k ≤ H.income b k := le_max_right ..
  constructor
  · refine max_le (ht _) ?_
    linarith only [ha,mul_nonneg H.tilt hp,hu j]
  refine max_le (add_nonneg (mul_nonneg H.lower (ht _))
    (mul_nonneg (sub_nonneg.mpr H.upper) (ht _))) ?_
  rw [ha]
  have hh := hu (j+1)
  rw [hb] at hh
  linarith only [mul_le_mul_of_nonneg_left (hu j) H.lower,
    mul_le_mul_of_nonneg_left hh (sub_nonneg.mpr H.upper),mul_le_mul_of_nonneg_right H.risk hp]

def returns : Returns P.weight where
  income := H.income
  blank := H.end_paid
  rate _ _ := H.d
  step b j _ := H.renewal b j

end Fund

end QXY.Polar
