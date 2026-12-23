module

public import QXY.FixedStar
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! One offer at the source of each oriented bond and separation of all frozen factors. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Weave

open QXY.Ray QXY.Rough QXY.Mark QXY.Polar QXY.Cascade QXY.Mosaic

variable {m n d : ℕ} (σ τ : State m n) (B : Finset (Site n)) (v : Tray n d) (r : Script n d)

def trayWt := law Mosaic.speed v.1 * law Mosaic.speed v.2.1 * law Mosaic.speed v.2.2

theorem tray_nn : 0 ≤ trayWt v := by
  have h := (law_weight (I := Arc n) Mosaic.speed_pos.le d).nn
  exact mul_nonneg (mul_nonneg (h _) (h _)) (h _)

theorem pack_law : law Mosaic.speed (pack v r) = trayWt v * law Mosaic.speed r := by
  rw [law,Fintype.prod_prod_type]
  unfold trayWt law
  simp only [Fintype.prod_prod_type (α₁ := Bool) (α₂ := Bool),Fintype.prod_bool,pack,ite_true,Bool.false_eq_true,ite_false,
    prod_mul_distrib]
  ring

theorem clock_offer (a : Arc n) :
    clock Mosaic.speed (r a) * (∏ x, live σ τ B v r x a) =
      withGate (profile σ τ v) B r a := by
  by_cases ha : Clear B a.1 <;> simp [live,withGate,ha,issued]

theorem strip_identity :
    law Mosaic.speed (pack v r) * paint σ τ B (pack v r) =
      gatedLaw (profile σ τ v) B r * (trayWt v * frozen σ τ B v (strip B r)) := by
  rw [paint,pack_law]
  conv_lhs => arg 2; arg 2; ext x; rw [label_strip]
  rw [prod_mul_distrib,prod_comm (f := live σ τ B v r),← frozen,law]
  have he : (∏ a, clock Mosaic.speed (r a)) * (∏ a, ∏ x, live σ τ B v r x a) =
      gatedLaw (profile σ τ v) B r := by
    rw [← prod_mul_distrib]; simp only [clock_offer,gatedLaw]
  rw [← he]
  ring

end QXY.Weave
