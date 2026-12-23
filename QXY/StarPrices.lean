module

public import QXY.StarTariff
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Sum all the tests at a vertex, including their multiplicities. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Weave

open QXY.Ray QXY.Rough QXY.Mark QXY.Polar QXY.Cascade QXY.Mosaic

variable {m n d : ℕ} {σ τ : State m n} {x : Site n} {a : Arc n} {b : Bool}
variable {s t : Frame n d} {u : Event (TypeArc n)} {E A : Finset (Moment n)} {j k l : ℕ}
variable {w : List (Arc n)} {c : ℝ}

open Real

def tariff (n : ℕ) : Tariff (n:=n) Key where
  rate := flowRate
  useGauge _ t := match t with
    | none => false
    | some (some (.inl _)) => false
    | _ => true
  price := priceAt
  atSite := flow_local
  opposed x t v := add_nonneg (flow_nn x t v) (flow_nn x t _)
  nn x t := by
    rcases t with _|(_|(u|(_|g))) <;> simp only [priceAt] <;> positivity

def ceiling : ℝ := 255/10000000

theorem total_cost (x : Site n) : (∑ t, (tariff n).price x t) ≤ ceiling := by
  have h₁ : ((near x).card:ℝ) ≤ 8 := by exact_mod_cast near_card x
  change (∑ t : Key x, priceAt x t) ≤ _
  simp only [Key,Hazard,Fintype.sum_option,Fintype.sum_sum_type,priceAt,sum_const,card_univ,
    Fintype.card_sum,Nat.cast_add,Fintype.card_prod,Fintype.card_coe,Fintype.card_bool,nsmul_eq_mul,Nat.cast_ofNat,
    Nat.cast_mul,ceiling]
  linarith only [panel_price,escape_price,shared_price,
    mul_le_mul h₁ ratio_price (by positivity) (by norm_num),
    mul_le_mul h₁ shared_price (by positivity) (by norm_num)]

end QXY.Weave
