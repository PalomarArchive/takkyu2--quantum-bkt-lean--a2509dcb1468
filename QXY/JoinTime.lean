module

public import QXY.Exterior
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The two time intervals give the full Gibbs trace, also for diagonal insertions. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Ray

open Matrix NormedSpace

variable {m n : ℕ} {c a : ℝ}

theorem both_sum (ha : 0 ≤ a) (hc : 0 ≤ c) (σ τ : State m n) :
    HasSum (combined a c σ τ) (evol m n c τ σ * evol m n a σ τ) :=
  (step_sum hc τ σ).mul (step_sum ha σ τ) (combined_weight ha hc σ τ).sum

theorem see_initial (ha : 0 ≤ a) (hc : 0 ≤ c) (P : State m n → Prop) :
    observe a (exterior m n hc) (fun i _ => P i.1.1) =
      ∑ σ, evol m n (a+c) σ σ * bit (P σ) := by
  rw [observe_pairs ha hc]
  simp only [tsum_mul_right,(both_sum ha hc _ _).tsum_eq,← sum_mul,← evol_mul]
  refine sum_congr rfl fun σ _ => ?_
  rw [Matrix.mul_apply]
  exact congrArg (· * _) (sum_congr rfl fun τ _ => mul_comm ..)

theorem amount_eq (ha : 0 ≤ a) (hc : 0 ≤ c) (m n : ℕ) :
    amount a (exterior m n hc) = part m n (a+c) := by
  rw [amount,see_initial ha hc (fun _ => True)]
  simp only [bit_true trivial,mul_one]
  rfl

theorem see_small (ha : 0 ≤ a) (hc : 0 ≤ c) (F : List (Arc n) → Prop) (m : ℕ) :
    observe a (exterior m n hc) (fun _ u => F u) =
      ∑ σ, ∑ τ, (∑' t : Term n, stepEntry a σ τ t * bit (F (word t))) * evol m n c τ σ := by
  rw [observe_pairs ha hc]
  refine sum_congr rfl fun σ _ => sum_congr rfl fun τ _ => ?_
  have h := ((combined_weight ha hc σ τ).mask (fun z => F (word z.2))).sum
  rw [h.tsum_prod]
  simp only [combined,mul_assoc,tsum_mul_left,tsum_mul_right,(step_sum hc τ σ).tsum_eq]
  exact mul_comm ..

end QXY.Ray
