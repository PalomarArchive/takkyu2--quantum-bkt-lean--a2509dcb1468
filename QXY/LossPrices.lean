module

public import QXY.HalfStar
public import QXY.JointGrant
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Five families of exponential tests, with a fixed price independent of the endpoints. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Mark

open QXY.Ray QXY.Rough QXY.Polar
variable {m n : ℕ} {σ τ : State m n} {x : Site n} {c : ℝ} {u : List (Arc n)}

abbrev Token (x : Site n) := Option (Option (Option (Bool ⊕ ↥(near x))))

def rateOn (A : Finset (Arc n)) (r : ℝ) (v : Arc n) := if v ∈ A then r else 0

def intensity (x : Site n) : Token x → Arc n → ℝ
  | none => fun _ => 0
  | some none => rateOn (near x) (Real.log (1+9/20))
  | some (some none) => fun _ => 0
  | some (some (some (.inl b))) => rateOn (half x b) (7/25)
  | some (some (some (.inr v))) => rateOn {v.val} (5/4)

def demand (x : Site n) : Token x → ℝ
  | none => budget/2
  | some none => 2*(1/2^29)
  | some (some none) => Real.exp (-(199/10))
  | some (some (some (.inl _))) => Real.exp (-(104/5))
  | some (some (some (.inr _))) => Real.exp (-23)

theorem intensity_nn (x : Site n) (t : Token x) (v : Arc n) : 0 ≤ intensity x t v := by
  have hh := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 1+9/20)
  rcases t with _|(_|(_|(b|a))) <;> simp only [intensity,rateOn] <;>
    first | exact le_rfl | split <;> first | exact hh | norm_num

def prices (n : ℕ) : Tariff (n := n) Token where
  rate := intensity
  useGauge _ t := match t with
    | some none => true
    | some (some none) => true
    | some (some (some (.inl _))) => true
    | _ => false
  price := demand
  atSite x t := by
    intro v hv
    rcases t with _|(_|(_|(b|a)))
    · rfl
    · exact ite_eq_right (mt mem_near.mp hv)
    · rfl
    · exact ite_eq_right (mt half_hit hv)
    change (if v ∈ ({a.val} : Finset (Arc n)) then (5:ℝ)/4 else 0) = 0
    exact ite_eq_right (fun h => hv (mem_near.mp (by rw [mem_singleton.mp h]; exact a.property)))
  opposed x t v := add_nonneg (intensity_nn x t v) (intensity_nn x t _)
  nn x t := by
    rcases t with _|(_|(_|(b|a))) <;> simp only [demand,budget] <;> positivity

theorem total_price (x : Site n) : (∑ t, (prices n).price x t) ≤ 1/64000000 := by
  have h₁ := exp_bound (v := 199/10) (k := 28) (by norm_num)
  have h₂ := exp_bound (v := 104/5) (k := 30) (by norm_num)
  have h₃ := exp_bound (v := 23) (k := 33) (by norm_num)
  have h₅ : ((near x).card:ℝ) ≤ 8 := by exact_mod_cast near_card x
  change (∑ t : Token x, demand x t) ≤ _
  simp only [Token,Fintype.sum_option,Fintype.sum_sum_type,demand,sum_const,card_univ,
    Fintype.card_coe,Fintype.card_bool,nsmul_eq_mul,Nat.cast_ofNat,budget]
  linarith only [h₁,h₂,mul_le_mul h₅ h₃ (Real.exp_pos _).le (by norm_num)]

end QXY.Mark
