module

public import QXY.MarkArc
public import QXY.Residual
public import QXY.PrismTest
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Push the retained clocks to the residual script and the remaining integer current. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Mark

open QXY.Ray QXY.Rough QXY.Pulse
variable {n d : ℕ} (B : Finset (Site n))

def remaining (s : Script n d) := ∏ e, restLaw B e (groupSlots n d s e)

def distributed (y : Script n d × Current n) :=
  remaining B y.1 * ∏ e, openLaw B e (y.2 e)

theorem duo_weight (d : ℕ) (e : Bond n) : Weight (duoLaw (d := d) B e) := by
  unfold duoLaw
  by_cases h : Clear B e
  · simpa only [h,ite_true] using reduced_weight d
  simp only [h,ite_false]
  have hh := clock_weight (show (0:ℝ) ≤ 3 by norm_num) d
  exact hh.pair hh

theorem duo_push (d : ℕ) (e : Bond n) :
    Push (duoLaw (d := d) B e) (send B e)
      (fun y => restLaw B e y.1 * openLaw B e y.2) := by
  unfold duoLaw send
  by_cases h : Clear B e
  · have he := reduced_push d
    simp only [restLaw,openLaw,h,ite_true]
    exact he.const_left (emptySlot d,emptySlot d)
  simp only [restLaw,openLaw,h,ite_false]
  exact (push_id (original (d := d))).const_right (0:ℤ)

theorem active_weight (d : ℕ) : Weight (activeLaw (d := d) B) := by
  have h₁ := Ray.weight_product (D := fun _ => Duo d) (w := duoLaw B) (duo_weight B d)
  refine ⟨fun s => ?_,?_⟩
  · rw [active_duo]
    exact h₁.nn _
  exact ((groupSlots n d).summable_iff.mpr h₁.sum).congr fun s => (active_duo B s).symm

set_option maxHeartbeats 800000 in
theorem active_push (d : ℕ) :
    Push (activeLaw (d := d) B) (fun s => (strip B s,free B s)) (distributed B) := by
  have h₁ : Push (activeLaw B) (groupSlots n d)
      (fun r => ∏ e, duoLaw B e (r e)) := by
    apply push_equiv
    exact active_duo (d := d) B
  have h₂ := push_product (D := fun _ => Duo d) (E := fun _ => Duo d × ℤ)
    (e := send B) (p := duoLaw B)
    (q := fun e y => restLaw B e y.1 * openLaw B e y.2)
    (duo_weight B d) (duo_push B d)
  have h₃ := push_equiv (distribute n d)
    (p := fun y => ∏ e, restLaw B e (y e).1 * openLaw B e (y e).2)
    (q := distributed B) (by
      intro y
      simp [distributed,remaining,distribute,prod_mul_distrib])
  have h := (h₁.trans (active_weight B d) h₂).trans (active_weight B d) h₃
  simp only [send_eq] at h
  exact h

theorem remaining_nn (s : Script n d) : 0 ≤ remaining B s := by
  refine prod_nonneg fun e _ => ?_
  rw [restLaw]
  split
  · exact bit_nn _
  exact mul_nonneg (clock_nn (by norm_num : (0:ℝ)≤3) _) (clock_nn (by norm_num : (0:ℝ)≤3) _)

end QXY.Mark
