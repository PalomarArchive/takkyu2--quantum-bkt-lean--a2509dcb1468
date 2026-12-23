module

public import QXY.JointMoment
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Normalizing the exponential clock and endpoint weight in each thermal matrix entry. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Mark

open Matrix NormedSpace QXY.Ray QXY.Rough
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

theorem price_sum (hn : Even (side n)) (ha : 0 < a) (hc : 0 ≤ c) (ht : 1 ≤ a+c)
    (hg : ∀ v, 0 ≤ g v) (m : ℕ) (S : Finset (Site n)) :
    (∑ σ : State m n, ∑ τ, priceCell a c g S σ τ) ≤ part m n (a+c) := by
  simp only [priceCell,← sum_div]
  rw [div_le_iff₀ (Real.exp_pos _),mul_comm (part ..)]
  exact joint_moment hn ha hc ht hg m S

end QXY.Mark
