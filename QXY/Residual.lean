module

public import QXY.Paired
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Sum all free clocks at fixed schedules on the other bonds. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Ray

variable {n m d : ℕ}

def distribute (n d : ℕ) :
    (Bond n → Duo d × ℤ) ≃ Script n d × Current n where
  toFun y := ((groupSlots n d).symm (fun e => (y e).1),fun e => (y e).2)
  invFun t e := (groupSlots n d t.1 e,t.2 e)
  left_inv y := by simp
  right_inv y := by simp

variable (p : Settings) (σ τ : State m n) (B : Finset (Site n))

def remaining (s : Script n d) := ∏ e, restLaw p B e (groupSlots n d s e)
def distributed (y : Script n d × Current n) :=
  remaining p B y.1 * ∏ e, channel (profiles p σ B) e (y.2 e)

theorem send_eq (s : Script n d) :
    distribute n d (fun e => send B e (groupSlots n d s e)) = (strip B s,free B s) := by
  refine Prod.ext ?_ ?_
  · funext a
    rcases a with ⟨e,i⟩
    cases i <;> by_cases he : Clear B e <;> simp [distribute,groupSlots,strip,send,he]
  funext e
  by_cases he : Clear B e <;> simp [distribute,groupSlots,send,free,net,counts,he]

set_option maxHeartbeats 800000 in
theorem active_push (d : ℕ) :
    Push (activeLaw (d := d) p σ B) (fun s => (strip B s,free B s)) (distributed p σ B) := by
  have h₁ : Push (activeLaw p σ B) (groupSlots n d)
      (fun r => ∏ e, duoLaw p σ B e (r e)) := by
    apply push_equiv
    exact active_duo (d := d) p σ B
  have h₂ := push_product (D := fun _ => Duo d) (E := fun _ => Duo d × ℤ)
    (e := send B) (p := duoLaw p σ B)
    (q := fun e y => restLaw p B e y.1 * channel (profiles p σ B) e y.2)
    (duo_weight p σ B d) (duo_push p σ B d)
  have h₃ := push_equiv (distribute n d)
    (p := fun y => ∏ e, restLaw p B e (y e).1 * channel (profiles p σ B) e (y e).2)
    (q := distributed p σ B) (by
      intro y
      simp [distributed,remaining,distribute,prod_mul_distrib])
  have h := (h₁.trans (active_weight p σ B d) h₂).trans (active_weight p σ B d) h₃
  simp only [send_eq] at h
  exact h

def dressed (y : Script n d × Current n) :=
  remaining p B y.1 * paint p σ τ B y.1 *
    transport (profiles p σ B) (demand σ τ y.1) y.2

theorem paint_push (d : ℕ) :
    Push (showing (d := d) p σ τ B) (fun s => (strip B s,free B s)) (dressed p σ τ B) := by
  let g (y : Script n d × Current n) := paint p σ τ B y.1 *
    bit (Charges (demand σ τ y.1) (realFlow y.2))
  have hs : showing (d := d) p σ τ B =
      fun s => activeLaw p σ B s * g (strip B s,free B s) := by
    funext s
    rw [showing,strip_identity,fits_net B,mul_assoc]
  have ht : dressed (d := d) p σ τ B = fun y => distributed p σ B y * g y := by
    funext y
    unfold dressed distributed transport g
    ring
  rw [hs,ht]
  exact (active_push p σ B d).test g

theorem remaining_nn (s : Script n d) : 0 ≤ remaining p B s := by
  refine prod_nonneg fun e _ => ?_
  rw [restLaw]
  split
  · exact bit_nn _
  exact mul_nonneg (clock_nn p.positive.le _) (clock_nn p.positive.le _)

end QXY.Ray
