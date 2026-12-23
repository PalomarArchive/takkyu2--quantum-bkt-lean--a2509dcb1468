module

public import QXY.StarPrices
public import QXY.OuterMeter
public import QXY.PairPrice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A failed test pays the full unit loss. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Weave

open QXY.Ray QXY.Rough QXY.Mark QXY.Polar QXY.Cascade QXY.Mosaic

variable {m n d : ℕ} {σ τ : State m n} {x : Site n} {a : Arc n} {b : Bool}
variable {s t : Frame n d} {u : Event (TypeArc n)} {E A : Finset (Moment n)} {j k l : ℕ}
variable {w : List (Arc n)} {c : ℝ}

open Real

def line (σ τ : State m n) (c : ℝ) (w : List (Arc n)) (x : Site n) (k : Key x) :=
  priceAt x k * exp (Polar.spent (duration m) c x (flowRate x k)
    ((tariff n).useGauge x k) σ τ w)

theorem line_nn (σ τ : State m n) (c : ℝ) (w : List (Arc n)) (x : Site n) (k : Key x) :
    0 ≤ line σ τ c w x k :=
  mul_nonneg ((tariff n).nn x k) (exp_pos _).le

theorem priced_risk (u : Option (Hazard x)) {r : ℝ} (hp : priceAt x (risk x u) = exp (-r))
    (he : r ≤ Polar.spent (duration m) c x (flowRate x (risk x u)) true σ τ w) :
    1 ≤ (tariff n).ledger σ τ (duration m) c w x := by
  refine le_trans ?_ (single_le_sum (f:=line σ τ c w x)
    (fun _ _ => line_nn ..) (mem_univ (risk x u)))
  rw [line,hp,← exp_add]
  apply one_le_exp
  change 0 ≤ -r + Polar.spent (duration m) c x (flowRate x (risk x u)) true σ τ w
  linarith

theorem price_failure (hm : Size m) (hc : 999*duration m ≤ c) (h : ¬Stable σ τ x w) :
    1 ≤ (tariff n).ledger σ τ (duration m) c w x := by
  by_cases hi : Interior σ τ x
  case neg =>
    apply priced_risk none (r:=14) rfl
    change 14 ≤ Polar.spent (duration m) c x (fun _ => 0) true σ τ w
    simpa [Polar.spent,readingCost,overhead] using escaped hm (duration_pos _) hc hi
  unfold Stable at h
  replace h := fun hh => h ⟨hi,hh⟩
  rcases not_and_or.mp h with h|h
  · push Not at h
    obtain ⟨b,hb⟩ := h
    exact priced_risk (some (.inl b)) (r:=16) rfl (half_price hm hi hc hb)
  rcases not_and_or.mp h with h|h
  · push Not at h
    obtain ⟨b,a,ha,hh⟩ := h
    let v : ↥(near x) := ⟨a,mem_near.mpr ha⟩
    exact priced_risk (some (.inr (.inl (b,v)))) (r:=16) rfl (traffic_price hm hi hc hh)
  push Not at h
  obtain ⟨a,ha,hh⟩ := h
  let v : ↥(near x) := ⟨a,mem_near.mpr ha⟩
  exact priced_risk (some (.inr (.inr v))) (r:=16) rfl (pair_price hm hi hc hh)

end QXY.Weave
