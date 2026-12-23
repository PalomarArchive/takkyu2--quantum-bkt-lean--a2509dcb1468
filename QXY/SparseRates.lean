module

public import QXY.GaugePair
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The exact moment cost is additive for clocks on a sparse set. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Polar

open Matrix NormedSpace QXY.Ray QXY.Rough QXY.Mark
open scoped Matrix.Norms.Operator

variable {m n : ℕ} {σ τ : State m n} {S : Finset (Site n)}
  {a c ρ : ℝ} {g : Arc n → ℝ}

def tickBill (a c : ℝ) (g : Arc n → ℝ) (S : Finset (Site n)) (σ τ : State m n)
    (w : List (Arc n)) :=
  readingCost g w + (∑ x ∈ S, measuredPair a c σ τ x) - a*cap m^2*overhead g

def priceCell (a c : ℝ) (g : Arc n → ℝ) (S : Finset (Site n)) (σ τ : State m n) :=
  (exp (gen m n (raiseRate a g)) σ τ * metered a c S m τ σ) /
    Real.exp (a*cap m^2*overhead g)

theorem cell_price (ha : 0 ≤ a) (hc : 0 ≤ c) (g : Arc n → ℝ)
    (S : Finset (Site n)) (σ τ : State m n) :
    HasSum (fun z : Term n × Term n => combined a c σ τ z *
      Real.exp (tickBill a c g S σ τ (word z.2))) (priceCell a c g S σ τ) := by
  let w := raiseRate a g
  have hw : ∀ v, 0 ≤ w v := fun v => mul_nonneg ha (Real.exp_pos _).le
  have he := step_sum hc τ σ
  have hf := entry_sum hw σ τ
  have hs := ((step_weight hc τ σ).pair
    (show Weight (entry w σ τ) from ⟨entry_nn hw σ τ,hf.summable⟩)).sum
  have ht := (he.mul hf hs).mul_right (Real.exp (∑ x ∈ S, measuredPair a c σ τ x))
  unfold priceCell
  rw [metered_cell,mul_comm _ (evol m n c τ σ),← mul_assoc,mul_comm _ (evol m n c τ σ)]
  refine (ht.div_const _).congr_fun fun z => ?_
  unfold w
  rw [combined,tickBill,Real.exp_sub,Real.exp_add,entry_raise]
  ring

theorem price_sum (ha : 0 < a) (hc : 0 ≤ c) (ht : Normal m n (a+c))
    (hg : Opposed g) (hs : Sparse S) :
    (∑ σ : State m n, ∑ τ, priceCell a c g S σ τ) ≤ part m n (a+c) := by
  simp only [priceCell,← sum_div]
  rw [div_le_iff₀ (Real.exp_pos _),mul_comm (part ..)]
  exact joint_moment ha hc ht hg hs


theorem aggregate_opposed {U : S → Arc n → ℝ} (h : ∀ x, Opposed (U x)) :
    Opposed (aggregate U) := by
  intro v
  rw [aggregate,aggregate,← sum_add_distrib]
  exact sum_nonneg fun x _ => h x v

theorem unique_hit (hs : Sparse S) {x y : ↥S} {v : Arc n}
    (hx : hit x.val v) (hy : hit y.val v) : x = y := by
  have he : ¬(src v ∈ S ∧ dst v ∈ S) := fun h => hs v h.1 h.2
  have hx' := x.property
  have hy' := y.property
  apply Subtype.ext
  unfold hit at hx hy
  grind

theorem total_ends (hs : Sparse S) {U : S → Arc n → ℝ} (h : ∀ x, AtSite x.val (U x)) :
    overhead (aggregate U) = ∑ x, overhead (U x) := by
  rw [overhead]
  simp only [overhead]
  rw [sum_comm (s:=univ) (f:=fun x : S => fun v => Real.exp (U x v)-1)]
  refine sum_congr rfl fun v _ => ?_
  by_cases hh : ∃ x : S, hit x.val v
  · obtain ⟨x,hx⟩ := hh
    have hz (y : S) (_ : y ∈ univ) (hne : y ≠ x) : U y v = 0 := h y v fun hy =>
      hne (unique_hit hs hy hx)
    rw [aggregate,sum_eq_single_of_mem x (mem_univ _) hz,
      sum_eq_single_of_mem x (mem_univ _) (fun y hy hxy => by simp [hz y hy hxy])]
  have hz (x : S) : U x v = 0 := h x v fun hx => hh ⟨x,hx⟩
  simp [aggregate,hz]

end QXY.Polar
