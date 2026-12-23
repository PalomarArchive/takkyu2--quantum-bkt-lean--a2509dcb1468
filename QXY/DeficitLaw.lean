module

public import QXY.Tariff
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Compare products of bounded losses to the full partition function, at the exact exponential costs. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Polar

open QXY.Ray QXY.Rough QXY.Mark

variable {m n : ℕ} {σ τ : State m n} {S : Finset (Site n)}
  {a c p : ℝ} {g : Arc n → ℝ}
  {T : Site n → Type} [∀ x, Fintype (T x)]

structure Loss (m n : ℕ) where
  value : State m n → State m n → List (Arc n) → Site n → ℝ
  nn : ∀ σ τ u x, 0 ≤ value σ τ u x
  le : ∀ σ τ u x, value σ τ u x ≤ 1

namespace Loss

variable (F : Loss m n)

def all (S : Finset (Site n)) (σ τ : State m n) (u : List (Arc n)) :=
  ∏ x ∈ S, F.value σ τ u x

theorem all_nn (S : Finset (Site n)) (σ τ : State m n) (u : List (Arc n)) :
    0 ≤ F.all S σ τ u := prod_nonneg fun _ _ => F.nn ..

theorem all_le (S : Finset (Site n)) (σ τ : State m n) (u : List (Arc n)) :
    F.all S σ τ u ≤ 1 := prod_le_one₀ (fun _ _ => F.nn ..) fun _ _ => F.le ..

def joint (a c : ℝ) (S : Finset (Site n)) :=
  ∑ σ, ∑ τ, ∑' z : Term n × Term n, combined a c σ τ z * F.all S σ τ (word z.2)

end Loss

namespace Tariff

variable (C : Tariff T) (F : Loss m n)
  (h : ∀ σ τ w x, F.value σ τ w x ≤ C.ledger σ τ a c w x)
include h

theorem entries (ha : 0 ≤ a) (hc : 0 ≤ c) (hs : Sparse S) (σ τ : State m n) :
    (∑' z : Term n × Term n, combined a c σ τ z * F.all S σ τ (word z.2)) ≤
      ∑ t : Chooses S T, C.bill t * priceCell a c (C.charge t) (C.labels t) σ τ := by
  have hh := ((combined_weight ha hc σ τ).test (fun z => F.all_nn S σ τ (word z.2))
    (fun z => F.all_le S σ τ (word z.2))).sum.hasSum
  have he := hasSum_sum (s:=univ) (fun t : Chooses S T => fun _ =>
    (cell_price ha hc (C.charge t) (C.labels t) σ τ).mul_left (C.bill t))
  refine hasSum_le (fun z => ?_) hh he
  simp only [mul_left_comm (C.bill _) (combined _ _ _ _ _),← mul_sum,
    ← C.expansion hs]
  exact mul_le_mul_of_nonneg_left (prod_le_prod₀ (fun _ _ => F.nn ..)
    (fun _ _ => h ..)) ((combined_weight ha hc σ τ).nn z)

theorem joint (ha : 0 < a) (hc : 0 ≤ c) (ht : Normal m n (a+c))
    (hp : ∀ x, (∑ i, C.price x i) ≤ p) (hs : Sparse S) :
    F.joint a c S ≤ p^S.card * part m n (a+c) := by
  refine le_trans (sum_le_sum (fun σ _ => sum_le_sum (fun τ _ =>
    C.entries F h ha.le hc hs σ τ))) ?_
  have hx (σ : State m n) := sum_comm (s := (univ : Finset (State m n)))
    (t := (univ : Finset (Chooses S T))) (f := fun τ t =>
      C.bill t * priceCell a c (C.charge t) (C.labels t) σ τ)
  simp_rw [hx]
  rw [sum_comm]
  simp only [← mul_sum]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (C.total hp S)
    (part_pos m n (a+c)).le)
  rw [sum_mul]
  exact sum_le_sum fun t _ => mul_le_mul_of_nonneg_left (price_sum ha hc ht
    (aggregate_opposed fun _ => C.opposed _ _) (monitored_sparse hs _)) (C.bill_nn t)

end Tariff

end QXY.Polar
