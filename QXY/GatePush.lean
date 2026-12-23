module

public import QXY.GatePrice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! One endpoint takes the common normalization. The retained current law is independent of both tests. -/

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

def sideAt (b : Bool) := if b then Y else X
def rateAt (b : Bool) (z : Duo d) :=
  (X.sideAt Y b).accept z * if b then 1 else X.exchange Y d (netCount z)

def take (z : Duo d) := X.pool Y z * X.exchange Y d (netCount z)

theorem rate_nn (b : Bool) (z : Duo d) : 0 ≤ X.rateAt Y b z := by
  refine mul_nonneg (accept_nn ..) ?_
  split
  · exact zero_le_one
  exact X.exchange_nn Y ..

theorem rate_le (b : Bool) (z : Duo d) : X.rateAt Y b z ≤ (X.sideAt Y b).accept z := by
  refine mul_le_of_le_one_right (accept_nn ..) ?_
  split
  · exact le_rfl
  exact X.exchange_le Y ..

theorem cap_rate (b : Bool) (z : Duo d) : X.rateAt Y b z ≤ 1 :=
  (X.rate_le Y b z).trans (accept_le ..)

theorem rate_high (b : Bool) (z : Duo d) (h : (X.sideAt Y b).accept z = 1) :
    portion (netCount z).natAbs ≤ X.rateAt Y b z := by
  rw [rateAt,h,one_mul]
  split
  · exact portion_le _
  exact X.exchange_high Y ..

theorem rates (z : Duo d) :
    pairLaw z * (X.rateAt Y false z*X.rateAt Y true z) = X.take Y z := by
  simp only [rateAt,sideAt,take,pool,Bool.false_eq_true,ite_false,ite_true]
  ring

theorem take_weight (d : ℕ) : Weight (X.take Y (d:=d)) :=
  (X.pool_weight Y d).test (fun _ => X.exchange_nn Y d _) fun _ => X.exchange_le Y d _

theorem take_push (d : ℕ) : Push (X.take Y (d:=d)) netCount basis := by
  have h : Push (X.pool Y (d:=d)) netCount (X.price Y d) := to_slice _ (X.pool_weight Y d)
  have hh (j : ℤ) : X.price Y d j * X.exchange Y d j = basis j :=
    mul_div_cancel₀ _ (X.price_pos Y d j).ne'
  have hp := h.test (X.exchange Y d)
  simp only [hh] at hp
  exact hp

end Endpoint

end QXY.Mosaic
