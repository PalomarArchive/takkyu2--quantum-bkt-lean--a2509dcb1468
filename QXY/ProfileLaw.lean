module

public import QXY.ProfileGate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Push the active law to the current and the script on the blocked bonds. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Mosaic

open QXY.Ray QXY.Pulse Real

variable {a b c d k l n i j r s : ℕ} {x y z t h u v q : ℝ}
open QXY.Rough QXY.Mark
variable {m : ℕ} {x : Site n} {a : Arc n} {σ τ : State m n}
variable {s r : Script n d} {B : Finset (Site n)} {U : Site n → Endpoint}

variable (U : Site n → Endpoint) (B : Finset (Site n))

def kept (e : Bond n) (z : Duo d) :=
  if Clear B e then bit (z=(emptySlot d,emptySlot d)) else pairLaw z

def netLaw (e : Bond n) (j : ℤ) :=
  if Clear B e then basis j else bit (j=0)

def residue (s : Script n d) := ∏ e, kept B e (groupSlots n d s e)

def carried (y : Script n d × Current n) :=
  residue B y.1 * ∏ e, netLaw B e (y.2 e)

theorem bilateral_weight (d : ℕ) (e : Bond n) : Weight (openPair (d := d) U B e) := by
  unfold openPair
  by_cases h : Clear B e
  · simpa only [h,ite_true] using (leftEnd U e).take_weight (rightEnd U e) d
  simp only [h,ite_false]
  exact pair_weight d

theorem bilateral_push (d : ℕ) (e : Bond n) :
    Push (openPair (d := d) U B e) (send B e)
      (fun y => kept B e y.1 * netLaw B e y.2) := by
  unfold openPair send
  by_cases h : Clear B e
  · have he := (leftEnd U e).take_push (rightEnd U e) d
    simp only [kept,netLaw,h,ite_true]
    exact he.const_left (emptySlot d,emptySlot d)
  simp only [kept,netLaw,h,ite_false]
  exact (push_id (pairLaw (d := d))).const_right (0:ℤ)

theorem gated_weight_ok (d : ℕ) : Weight (gatedLaw (d := d) U B) := by
  have h₁ := Ray.weight_product (D := fun _ => Duo d) (w := openPair U B) (bilateral_weight U B d)
  refine ⟨fun s => ?_,?_⟩
  · rw [grouped]
    exact h₁.nn _
  exact ((groupSlots n d).summable_iff.mpr h₁.sum).congr fun s => (grouped U B s).symm

set_option maxHeartbeats 800000 in
theorem gated_push (d : ℕ) :
    Push (gatedLaw (d := d) U B) (fun s => (strip B s,free B s)) (carried B) := by
  have h₁ : Push (gatedLaw U B) (groupSlots n d)
      (fun r => ∏ e, openPair U B e (r e)) := by
    apply push_equiv
    exact grouped (d := d) U B
  have h₂ := push_product (D := fun _ => Duo d) (E := fun _ => Duo d × ℤ)
    (e := send B) (p := openPair U B)
    (q := fun e y => kept B e y.1 * netLaw B e y.2)
    (bilateral_weight U B d) (bilateral_push U B d)
  have h₃ := push_equiv (distribute n d)
    (p := fun y => ∏ e, kept B e (y e).1 * netLaw B e (y e).2)
    (q := carried B) (by
      intro y
      simp [carried,residue,distribute,prod_mul_distrib])
  have h := (h₁.trans (gated_weight_ok U B d) h₂).trans (gated_weight_ok U B d) h₃
  simp only [send_eq] at h
  exact h

theorem residue_nn (s : Script n d) : 0 ≤ residue B s := by
  refine prod_nonneg fun e _ => ?_
  rw [kept]
  split
  · exact bit_nn _
  exact (pair_weight d).nn _

end QXY.Mosaic
