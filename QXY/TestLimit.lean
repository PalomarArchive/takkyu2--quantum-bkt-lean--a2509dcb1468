module

public import QXY.Terms
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! For fixed finite volume first take the grid to infinity. All word events are allowed. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Ray

open Filter Topology

variable {m n d : ℕ} (p : Settings) (σ τ : State m n) (F : List (Arc n) → Prop)

def sliceTime (p : Settings) (m : ℕ) := p.t / cap m ^ 2

theorem slice_pos (m : ℕ) : 0 < sliceTime p m := by
  have hc := cap_pos m
  exact div_pos p.positive (by positivity)

def expense (n : ℕ) := (∑' l, poisson p.t l) ^ Fintype.card (Arc n)

theorem law_expense (n d : ℕ) :
    HasSum (law (d := d) (I := Arc n) p.t) (expense p n) := by
  have h := series_product (I := Arc n) (D := fun _ => Slot d)
    (w := fun _ => clock p.t) (v := fun _ => ∑' l, poisson p.t l)
    (fun _ => clock_series p.positive.le d) (fun _ => clock_nn p.positive.le)
  rw [prod_const,card_univ] at h
  exact h

def gateTest (σ τ : State m n) (F : List (Arc n) → Prop) (u : List (Arc n)) :=
  normalized σ τ u * bit (F u)

theorem gate_nn (u : List (Arc n)) : 0 ≤ gateTest σ τ F u :=
  mul_nonneg (normalized_nn ..) (bit_nn _)

theorem gate_le (u : List (Arc n)) : gateTest σ τ F u ≤ 1 :=
  (mul_le_of_le_one_right (normalized_nn ..) (bit_le _)).trans (normalized_le ..)

theorem output_bound (d : ℕ) :
    |output p.t (gateTest σ τ F) d| ≤ expense p n := by
  have hw := law_weight (I := Arc n) p.positive.le d
  have ht := hw.test (fun s => gate_nn σ τ F (reading s)) (fun s => gate_le σ τ F (reading s))
  rw [output,abs_of_nonneg (tsum_nonneg ht.nn)]
  exact hasSum_le (fun s => mul_le_of_le_one_right (hw.nn s) (gate_le ..))
    ht.sum.hasSum (law_expense p n d)

theorem term_gate (t : Term n) :
    poisson p.t t.1 * gateTest σ τ F (word t) =
      stepEntry (sliceTime p m) σ τ t * bit (F (word t)) := by
  simp only [gateTest,normalized,word,List.length_ofFn,stepEntry,poisson,sliceTime,
    div_eq_mul_inv]
  ring

theorem output_limit :
    Tendsto (output p.t (gateTest σ τ F)) atTop
      (𝓝 (∑' t : Term n, stepEntry (sliceTime p m) σ τ t * bit (F (word t)))) := by
  have h := (step_weight (slice_pos p m).le σ τ).mask (fun t => F (word t))
  have he := (term_series h.nn).mp h.sum.hasSum
  have hg : HasSum (wordLevel p.t (gateTest σ τ F)) (∑' t, stepEntry (sliceTime p m) σ τ t *
      bit (F (word t))) := by
    refine he.congr_fun fun l => ?_
    rw [wordLevel,mul_sum]
    exact sum_congr rfl fun u _ => term_gate p σ τ F ⟨l,u⟩
  rw [← hg.tsum_eq]
  exact clock_limit p.positive.le (gate_nn σ τ F) (gate_le σ τ F)

end QXY.Ray
