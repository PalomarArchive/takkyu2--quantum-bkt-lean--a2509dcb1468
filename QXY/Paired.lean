module

public import QXY.Mask
public import QXY.NetLaw
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Pair the orientations on a bond. Record the exact schedule or the signed count. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Ray

abbrev Duo (d : ℕ) := Slot d × Slot d

variable {n m d : ℕ}

def groupSlots (n d : ℕ) : Script n d ≃ (Bond n → Duo d) where
  toFun s e := (s (e,false),s (e,true))
  invFun t a := if a.2 then (t a.1).2 else (t a.1).1
  left_inv s := by funext a; rcases a with ⟨e,i⟩; cases i <;> rfl
  right_inv _ := rfl

def send (B : Finset (Site n)) (e : Bond n) (r : Duo d) : Duo d × ℤ :=
  if Clear B e then ((emptySlot d,emptySlot d),(r.1.1:ℤ)-r.2.1) else (r,0)

def restLaw (p : Settings) (B : Finset (Site n)) (e : Bond n) (r : Duo d) :=
  if Clear B e then bit (r = (emptySlot d,emptySlot d)) else clock p.t r.1 * clock p.t r.2

def duoLaw (p : Settings) (σ : State m n) (B : Finset (Site n)) (e : Bond n) (r : Duo d) :=
  onArc p σ B (e,false) r.1 * onArc p σ B (e,true) r.2

variable (p : Settings) (σ : State m n) (B : Finset (Site n))

theorem thinned_weight (t : ℝ) (ht : 0 ≤ t) (d : ℕ) :
    Weight (fun r : Slot d => clock t r * thin p.ε p.T r) :=
  (clock_weight ht d).test (thin_nn _ _) (thin_le p.covered)

theorem onArc_weight (d : ℕ) (a : Arc n) : Weight (onArc (d := d) p σ B a) := by
  unfold onArc
  by_cases ha : Clear B a.1
  · simpa only [ha,ite_true] using
      thinned_weight p _ ((profiles p σ B).wide a.1).pos.le d
  simpa only [ha,ite_false] using clock_weight p.positive.le d

theorem active_weight (d : ℕ) : Weight (activeLaw (d := d) p σ B) :=
  weight_product (D := fun _ => Slot d) (w := onArc p σ B) (onArc_weight p σ B d)

theorem duo_weight (d : ℕ) (e : Bond n) : Weight (duoLaw (d := d) p σ B e) :=
  (onArc_weight p σ B d (e,false)).pair (onArc_weight p σ B d (e,true))

theorem duo_push (d : ℕ) (e : Bond n) :
    Push (duoLaw (d := d) p σ B e) (send B e)
      (fun y => restLaw p B e y.1 * channel (profiles p σ B) e y.2) := by
  unfold duoLaw send
  by_cases h : Clear B e
  · have ht := (profiles p σ B).wide e
    have hw := thinned_weight p _ ht.pos.le d
    have he := push_signed (damp_law ht.pos p.covered.1) hw
      (clock_thin _ p.ε p.T d)
    simp only [onArc,restLaw,channel,profiles,h,ite_true]
    exact he.const_left (emptySlot d,emptySlot d)
  simp only [onArc,restLaw,channel,profiles,h,ite_false]
  exact (push_id (fun r : Duo d => clock p.t r.1 * clock p.t r.2)).const_right (0:ℤ)

theorem active_duo (s : Script n d) :
    activeLaw p σ B s = ∏ e, duoLaw p σ B e (groupSlots n d s e) := by
  rw [activeLaw,Fintype.prod_prod_type]
  refine prod_congr rfl fun e _ => ?_
  rw [Fintype.prod_bool,mul_comm]
  rfl

end QXY.Ray
