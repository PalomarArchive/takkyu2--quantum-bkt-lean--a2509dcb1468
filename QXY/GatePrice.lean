module

public import QXY.EndpointGate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Normalize a pair at each signed current and bound the discount independently of the other endpoint. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Mosaic

open QXY.Ray QXY.Pulse Real

variable {a b c d k l n i j r s : ℕ} {x y z t h u v q : ℝ}
open QXY.Mark
variable {I : Type} [Fintype I] {p l₀ b₀ : ℕ} {w : Slot d} {u₀ : Event I}
open QXY.Rough
variable {j₀ : ℤ} {z₀ : Duo d}
namespace Endpoint
variable (X Y : Endpoint)

def pool (z : Duo d) := pairLaw z * (X.accept z * Y.accept z)
def price (d : ℕ) (j : ℤ) := slice netCount (X.pool Y (d:=d)) j
def exchange (d : ℕ) (j : ℤ) := basis j / X.price Y d j

theorem pool_le (z : Duo d) : X.pool Y z ≤ pairLaw z :=
  mul_le_of_le_one_right ((pair_weight d).nn _)
    ((mul_le_of_le_one_right (X.accept_nn _) (Y.accept_le _)).trans (X.accept_le _))

theorem pool_nn (z : Duo d) : 0 ≤ X.pool Y z :=
  mul_nonneg ((pair_weight d).nn _) (mul_nonneg (X.accept_nn _) (Y.accept_nn _))

theorem pool_weight (d : ℕ) : Weight (X.pool Y (d:=d)) :=
  ⟨X.pool_nn Y,Summable.of_nonneg_of_le (X.pool_nn Y) (X.pool_le Y) (pair_weight d).sum⟩

theorem pool_floor (z : Duo d) : screenLaw z ≤ X.pool Y z := by
  rw [screen_eq,pool]
  refine mul_le_mul_of_nonneg_left ?_ ((pair_weight d).nn z)
  by_cases h : passes z.1 z.2
  · rw [bit_true h,one_mul]
    exact mul_le_mul (X.accepts h) (Y.accepts h) (exposure_pos _).le (X.accept_nn _)
  rw [bit_false h,zero_mul]
  exact mul_nonneg (X.accept_nn _) (Y.accept_nn _)

theorem price_floor (d : ℕ) (j : ℤ) : basis j ≤ X.price Y d j :=
  (baseline d j).trans
    (slice_le (screen_weight d) (X.pool_weight Y d) (X.pool_floor Y) netCount j)

theorem price_pos (d : ℕ) (j : ℤ) : 0 < X.price Y d j :=
  (basis_pos _).trans_le (X.price_floor Y d j)

theorem exchange_le (d : ℕ) (j : ℤ) : X.exchange Y d j ≤ 1 :=
  (div_le_one (X.price_pos Y d j)).mpr (X.price_floor Y d j)
theorem exchange_nn (d : ℕ) (j : ℤ) : 0 ≤ X.exchange Y d j :=
  (div_pos (basis_pos _) (X.price_pos Y d j)).le

theorem exchange_high (d : ℕ) (j : ℤ) : portion j.natAbs ≤ X.exchange Y d j :=
  (le_div_iff₀ (X.price_pos Y d j)).mpr
    ((mul_le_mul_of_nonneg_left
      (slice_le (X.pool_weight Y d) (pair_weight d) (X.pool_le Y) netCount j)
      (portion_nn j.natAbs)).trans (full_income d j))

end Endpoint

end QXY.Mosaic
