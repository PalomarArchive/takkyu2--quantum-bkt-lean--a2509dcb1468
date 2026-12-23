module

public import QXY.LayerRates
public import QXY.PriceNumbers
public import QXY.WordLoss
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! One fee per test, retaining the orientation of each of the eight incident arcs. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Weave

open QXY.Ray QXY.Rough QXY.Mark QXY.Polar QXY.Cascade QXY.Mosaic

variable {m n d : ℕ} {σ τ : State m n} {x : Site n} {a : Arc n} {b : Bool}
variable {s t : Frame n d} {u : Event (TypeArc n)} {E A : Finset (Moment n)} {j k l : ℕ}
variable {w : List (Arc n)} {c : ℝ}

open Real
abbrev Hazard (x : Site n) := Bool ⊕ (Bool × ↥(near x)) ⊕ ↥(near x)
abbrev Key (x : Site n) := Option (Option (↥(near x) ⊕ Option (Hazard x)))

def risk (x : Site n) (h : Option (Hazard x)) : Key x := some (some (.inr h))
def flowRate (x : Site n) : Key x → Arc n → ℝ
  | none => fun _ => 0
  | some none => rateOn (near x) Book.gain
  | some (some (.inl v)) => rateOn {v.val} (log (16/5))
  | some (some (.inr none)) => fun _ => 0
  | some (some (.inr (some (.inl b)))) => rateOn (half x b) (39/100)
  | some (some (.inr (some (.inr (.inl (b,v)))))) =>
      rateOn (half x b) (1/4) + rateOn {v.val} 1
  | some (some (.inr (some (.inr (.inr v))))) =>
      rateOn (near x) (1/4) + rateOn {v.val,rev v.val} (3/4)

def priceAt (x : Site n) : Key x → ℝ
  | none => 4/50000000
  | some none => exp (-(1086/100))
  | some (some (.inl _)) => exp (1342/100)/10^13
  | some (some (.inr none)) => exp (-14)
  | some (some (.inr (some _))) => exp (-16)

theorem flow_nn (x : Site n) (k : Key x) (v : Arc n) : 0 ≤ flowRate x k v := by
  have h (A : Finset (Arc n)) (r : ℝ) (hr : 0 ≤ r) : 0 ≤ rateOn A r v := by
    unfold rateOn; split; exact hr; exact le_rfl
  rcases k with _|(_|(u|(_|(b|(⟨b,u⟩|u)))))
  · exact le_rfl
  · exact h _ _ Book.gain_pos.le
  · exact h _ _ (log_nonneg (by norm_num))
  · exact le_rfl
  · exact h _ _ (by norm_num)
  · exact add_nonneg (h _ _ (by norm_num)) (h _ _ (by norm_num))
  exact add_nonneg (h _ _ (by norm_num)) (h _ _ (by norm_num))

theorem reversed (h : hit x a) : hit x (rev a) := by simp [hit,or_comm] at *; exact h

theorem flow_local (x : Site n) (k : Key x) : AtSite x (flowRate x k) := by
  intro v hv
  have h₀ : v ∉ near x := mt mem_near.mp hv
  have h₁ (b) : v ∉ half x b := mt half_hit hv
  have h₂ (a : ↥(near x)) : v ≠ a.val := fun h => h₀ (h.symm ▸ a.property)
  have h₃ (a : ↥(near x)) : v ≠ rev a.val := fun h =>
    hv (h.symm ▸ reversed (mem_near.mp a.property))
  rcases k with _|(_|(u|(_|(b|(⟨b,u⟩|u))))) <;>
    simp [flowRate,rateOn,h₀,h₁,h₂,h₃]

end QXY.Weave
