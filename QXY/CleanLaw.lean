module

public import QXY.Dyes
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Integration of the free hopping clocks after the residual labels have been fixed. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Bose

open QXY.Ray

variable {n m ν d : ℕ}

def reference (n : ℕ) : State 0 n := fun _ => ⟨1,by decide⟩

variable (p : Settings) (ν : ℕ) (σ τ : State m n) (q : Shot n) (B : Finset (Site n))
  (s : Script n d)

theorem tag_strip (x : Site n) :
    tagAt p ν σ τ q B s x =
      tagAt p ν σ τ q B (strip B s) x * ∏ a, share p (reference n) B s x a := by
  by_cases hx : x ∈ B
  · have he (a : Arc n) : share p (reference n) B s x a = 1 := by
      by_cases ha : hit x a
      · rw [share,ite_eq_right (clear_away hx ha)]
      simp [share,offer,ha]
    simp only [tagAt,hx,ite_true,he,prod_const_one,mul_one]
    exact residual_agree p ν σ τ q (strip_agree hx s)
  rw [tagAt,tagAt,ite_eq_right hx,ite_eq_right hx,solid,solid,mul_assoc (_*_),← prod_mul_distrib]
  refine congrArg (_ * ·) (prod_congr rfl fun a _ => ?_)
  have h₁ : ((reference n x).val:ℝ) = 1 := by change ((1:ℕ):ℝ) = _; norm_num
  by_cases ha : Clear B a.1
  · rw [share,strip,ite_eq_left ha,ite_eq_left ha,← h₁,offer_empty,one_mul]
  rw [share,strip,ite_eq_right ha,ite_eq_right ha,mul_one]

theorem clean_identity :
    law p.t s * tags p ν σ τ q B s =
      activeLaw p (reference n) B s * tags p ν σ τ q B (strip B s) := by
  rw [tags]
  conv_lhs => arg 2; arg 2; ext x; rw [tag_strip]
  rw [prod_mul_distrib,prod_comm (f:=share p (reference n) B s),← tags,mul_left_comm,
    law,← prod_mul_distrib]
  simp only [clock_offer,activeLaw,mul_comm]

def wanted (σ τ : State m n) (q : Shot n) (s : Script n d) (x : Site n) :=
  demand σ τ s x - kick x q

@[simp] theorem wanted_zero : wanted σ τ none s = demand σ τ s := by
  funext x; simp [wanted,kick]

theorem wanted_plus (x : Site n) :
    wanted σ τ (some (0,x)) s = Dipole.changed x (demand σ τ s) 1 := by
  funext y
  rw [wanted,kick,Dipole.changed,Dipole.chargePair,Dipole.unitAt,Dipole.unitAt]
  ring

theorem wanted_minus (x : Site n) :
    wanted σ τ (some (x,0)) s = Dipole.changed x (demand σ τ s) (-1) := by
  funext y
  rw [wanted,kick,Dipole.changed,Dipole.chargePair,Dipole.unitAt,Dipole.unitAt]
  ring

theorem balanced_net :
    balanced σ τ q s ↔ Charges (wanted σ τ q (strip B s)) (realFlow (free B s)) := by
  unfold balanced Charges wanted demand
  refine forall_congr' fun x => ?_
  rw [← source_net x s,net_split B,map_add,source_net]
  constructor <;> intro h <;> linarith

def channelled (y : Script n d × Current n) :=
  remaining p B y.1 * tags p ν σ τ q B y.1 *
    transport (profiles p (reference n) B) (wanted σ τ q y.1) y.2

theorem clean_push (d : ℕ) :
    Push (dye (d:=d) p ν σ τ q B) (fun s => (strip B s,free B s)) (channelled p ν σ τ q B) := by
  let g (y : Script n d × Current n) := tags p ν σ τ q B y.1 *
    bit (Charges (wanted σ τ q y.1) (realFlow y.2))
  have hs : dye (d:=d) p ν σ τ q B =
      fun s => activeLaw p (reference n) B s * g (strip B s,free B s) := by
    funext s
    rw [dye,clean_identity,balanced_net σ τ q B,mul_assoc]
  have ht : channelled (d:=d) p ν σ τ q B =
      fun y => distributed p (reference n) B y * g y := by
    funext y
    unfold channelled distributed transport g
    ring
  rw [hs,ht]
  exact (active_push p (reference n) B d).test g

end QXY.Bose
