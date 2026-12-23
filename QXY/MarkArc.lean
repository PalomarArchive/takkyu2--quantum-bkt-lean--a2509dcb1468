module

public import QXY.IgnoreClear
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Collapse the two square roots on each bond and pair the directed rates. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Mark

open QXY.Ray QXY.Rough QXY.Pulse
variable {m n d : ℕ} (σ τ : State m n) (B : Finset (Site n)) (v : Tray n d) (s : Script n d)

theorem licence_prod (a : Arc n) :
    (∏ x, licence x s a) = bid s a := by
  let f := Real.sqrt (bid s a)
  have he (x : Site n) : licence x s a =
      (if src a = x then f else 1) * (if dst a = x then f else 1) := by
    by_cases hx : x = src a
    · subst x; simp [licence,hit,(src_ne_dst a).symm,f]
    by_cases hy : x = dst a
    · subst x; simp [licence,hit,src_ne_dst,f]
    simp [licence,hit,hx,hy,Ne.symm hx,Ne.symm hy]
  simp only [he,prod_mul_distrib,Fintype.prod_ite_eq,f]
  exact Real.mul_self_sqrt (bid_nn s a)

def onArc (a : Arc n) := if Clear B a.1 then
  clock 3 (s a) * bid s a else clock 3 (s a)

theorem clock_offer (a : Arc n) :
    clock 3 (s a) * (∏ x, live B s x a) = onArc B s a := by
  by_cases ha : Clear B a.1 <;> simp [live,onArc,ha,licence_prod]

def activeLaw := ∏ a, onArc B s a

theorem strip_identity :
    law 3 (pack v s) * paint σ τ B (pack v s) =
      activeLaw B s * (trayWt v * frozen σ τ B v (strip B s)) := by
  rw [paint,pack_law]
  conv_lhs => arg 2; arg 2; ext x; rw [label_strip]
  rw [prod_mul_distrib,prod_comm (f := live B s),← frozen,law]
  have he : (∏ a, clock 3 (s a)) * (∏ a, ∏ x, live B s x a) = activeLaw B s := by
    rw [← prod_mul_distrib]; simp only [clock_offer,activeLaw]
  rw [← he]
  ring

def original (r : Duo d) := clock 3 r.1 * clock 3 r.2

def duoLaw (e : Bond n) (r : Duo d) :=
  if Clear B e then reduced r else original r

def restLaw (e : Bond n) (r : Duo d) :=
  if Clear B e then bit (r = (emptySlot d,emptySlot d)) else original r

def openLaw (e : Bond n) (j : ℤ) :=
  if Clear B e then targetMass j else bit (j=0)

theorem clock_pair (e : Bond n) :
    onArc B s (e,false) * onArc B s (e,true) = duoLaw B e (groupSlots n d s e) := by
  by_cases he : Clear B e
  · simp only [onArc,duoLaw,he,ite_true,bid,Bool.false_eq_true,ite_false,
      reduced,gated,show groupSlots n d s e = (s (e,false),s (e,true)) from rfl]
    ring
  simp [onArc,duoLaw,he,original,groupSlots]

theorem active_duo :
    activeLaw B s = ∏ e, duoLaw B e (groupSlots n d s e) := by
  rw [activeLaw,Fintype.prod_prod_type]
  refine prod_congr rfl fun e _ => ?_
  rw [Fintype.prod_bool,mul_comm]
  exact clock_pair B s e

end QXY.Mark
