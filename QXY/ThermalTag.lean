module

public import QXY.TickBill
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A joint exponential tail from one of finitely many choices of the clock rates. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Mark

open Matrix NormedSpace QXY.Ray QXY.Rough
open scoped Matrix.Norms.Operator

variable {m n : ℕ} {σ τ : State m n} {S : Finset (Site n)}
  {a c ρ : ℝ} {g : Arc n → ℝ}

variable {T : Type} [Fintype T] {Q : T → Finset (Site n)} {W : T → Arc n → ℝ}
  {F : State m n → State m n → List (Arc n) → Prop}

theorem charge_cell (ha : 0 ≤ a) (hc : 0 ≤ c)
    (h : ∀ σ τ u, F σ τ u → ∃ t, ρ ≤ tickBill a c (W t) (Q t) σ τ u) (σ τ : State m n) :
    Real.exp ρ * (∑' z : Term n × Term n, combined a c σ τ z * bit (F σ τ (word z.2))) ≤
      ∑ t, priceCell a c (W t) (Q t) σ τ := by
  have hh := ((combined_weight ha hc σ τ).mask (fun z => F σ τ (word z.2))).sum.hasSum
  have he := hasSum_sum (s:=univ) (fun t _ => cell_price ha hc (W t) (Q t) σ τ)
  refine hasSum_le (fun z => ?_) (hh.mul_left _) he
  have hp := (combined_weight ha hc σ τ).nn z
  have hb (t : T) (_ : t ∈ (univ : Finset T)) :
      0 ≤ combined a c σ τ z * Real.exp (tickBill a c (W t) (Q t) σ τ (word z.2)) :=
    mul_nonneg hp (Real.exp_pos _).le
  by_cases ht : F σ τ (word z.2)
  · obtain ⟨t,ht'⟩ := h σ τ (word z.2) ht
    refine le_trans ?_ (single_le_sum hb (mem_univ t))
    rw [bit_true ht,mul_one,mul_comm]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ht') hp
  rw [bit_false ht,mul_zero,mul_zero]
  exact sum_nonneg hb

theorem charge_tag (hn : Even (side n)) (ha : 0 < a) (hc : 0 ≤ c) (ht : 1 ≤ a+c)
    (hw : ∀ t v, 0 ≤ W t v)
    (h : ∀ σ τ u, F σ τ u → ∃ t, ρ ≤ tickBill a c (W t) (Q t) σ τ u) :
    Real.exp ρ * observe a (exterior m n hc) (fun i u => F i.1.1 i.1.2 u) ≤
      Fintype.card T * part m n (a+c) := by
  rw [observe_pairs ha.le hc,mul_sum]
  simp only [mul_sum]
  refine le_trans (sum_le_sum (fun σ _ => sum_le_sum (fun τ _ =>
    charge_cell ha.le hc h σ τ))) ?_
  have hx (σ : State m n) := sum_comm (s := (univ : Finset (State m n)))
    (t := (univ : Finset T)) (f := fun τ t => priceCell a c (W t) (Q t) σ τ)
  simp_rw [hx]
  rw [sum_comm]
  simpa using (sum_le_sum (s := univ) (fun t _ => price_sum hn ha hc ht (hw t) m (Q t)))

end QXY.Mark
