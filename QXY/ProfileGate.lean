module

public import QXY.GatePush
public import QXY.Residual
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Use the outgoing orientation to assign exactly one endpoint factor per neighboring bond. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Mosaic

open QXY.Ray QXY.Pulse Real

variable {a b c d k l n i j r s : ℕ} {x y z t h u v q : ℝ}
open QXY.Rough QXY.Mark
variable {m : ℕ} {x : Site n} {a : Arc n} {σ τ : State m n}
variable {s r : Script n d} {B : Finset (Site n)} {U : Site n → Endpoint}

def leftEnd (U : Site n → Endpoint) (e : Bond n) := U (src (e,false))
def rightEnd (U : Site n → Endpoint) (e : Bond n) := U (src (e,true))

def offer (U : Site n → Endpoint) (s : Script n d) (a : Arc n) :=
  (leftEnd U a.1).rateAt (rightEnd U a.1) a.2 (groupSlots n d s a.1)

theorem origin (U : Site n → Endpoint) (a : Arc n) :
    (leftEnd U a.1).sideAt (rightEnd U a.1) a.2 = U (src a) := by
  rcases a with ⟨e,b⟩
  cases b <;> rfl

theorem offer_nn (U : Site n → Endpoint) (s : Script n d) (a : Arc n) : 0 ≤ offer U s a :=
  Endpoint.rate_nn ..
theorem offer_le (U : Site n → Endpoint) (s : Script n d) (a : Arc n) : offer U s a ≤ 1 :=
  Endpoint.cap_rate ..

theorem at_source (U : Site n → Endpoint) (s : Script n d) (a : Arc n) :
    offer U s a ≤ (U (src a)).accept (groupSlots n d s a.1) := by
  rw [← origin U a]
  exact Endpoint.rate_le ..

theorem offer_earned (h : (U (src a)).accept (groupSlots n d s a.1) = 1) :
    portion (netCount (groupSlots n d s a.1)).natAbs ≤ offer U s a := by
  rw [← origin U a] at h
  exact Endpoint.rate_high _ _ _ _ h

def withGate (U : Site n → Endpoint) (B : Finset (Site n)) (s : Script n d) (a : Arc n) :=
  if Clear B a.1 then clock speed (s a)*offer U s a else clock speed (s a)
def gatedLaw (U : Site n → Endpoint) (B : Finset (Site n)) (s : Script n d) :=
  ∏ a, withGate U B s a
def openPair (U : Site n → Endpoint) (B : Finset (Site n)) (e : Bond n) (z : Duo d) :=
  if Clear B e then (leftEnd U e).take (rightEnd U e) z else pairLaw z

theorem both_rates (U : Site n → Endpoint) (B : Finset (Site n)) (s : Script n d) (e : Bond n) :
    withGate U B s (e,false) * withGate U B s (e,true) = openPair U B e (groupSlots n d s e) := by
  by_cases h : Clear B e
  · simp only [withGate,openPair,h,ite_true,offer,← Endpoint.rates,pairLaw,groupSlots,
      Equiv.coe_fn_mk]
    ring
  simp [withGate,openPair,h,pairLaw,groupSlots]

theorem grouped (U : Site n → Endpoint) (B : Finset (Site n)) (s : Script n d) :
    gatedLaw U B s = ∏ e, openPair U B e (groupSlots n d s e) := by
  rw [gatedLaw,Fintype.prod_prod_type]
  refine prod_congr rfl fun e _ => ?_
  rw [Fintype.prod_bool,mul_comm]
  exact both_rates U B s e

end QXY.Mosaic
