module

public import QXY.WellTube
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A separable lower part of the physical path weight with a factor of one half per inserted operator. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Bose

open QXY.Ray

variable {n m ν d : ℕ} {p : Settings} {s r : Script n d} {x : Site n}
  {σ τ : State m n} {q : Shot n}

def solid (p : Settings) (ν : ℕ) (σ τ : State m n) (x : Site n) (s : Script n d) :=
  bit (usable p ν σ τ x) * minimumStay p ν (σ x).val * ∏ a, offer p 0 x 1 a (s a)

def touches (x : Site n) : Shot n → Prop
  | none => False
  | some (a,b) => x = a ∨ x = b

def discount (x : Site n) : Shot n → ℝ
  | none => 1
  | some (a,b) => (if x = a then (1:ℝ)/2 else 1) * (if x = b then (1:ℝ)/2 else 1)

def coupon : Shot n → ℝ
  | none => 1
  | some _ => 1/4

theorem coupon_eq (q : Shot n) : coupon q = ∏ x, discount x q := by
  rcases q with _|⟨a,b⟩
  · simp [coupon,discount]
  simp only [discount,coupon,prod_mul_distrib]
  norm_num

theorem discount_nn (x : Site n) (q : Shot n) : 0 ≤ discount x q := by
  rcases q with _|⟨a,b⟩
  · exact zero_le_one
  rw [discount]
  split_ifs <;> norm_num

theorem solid_nn (p : Settings) (ν : ℕ) (σ τ : State m n) (x : Site n) (s : Script n d) :
    0 ≤ solid p ν σ τ x s :=
  mul_nonneg (mul_nonneg (bit_nn _) (Real.exp_pos _).le) (prod_nonneg fun _ _ => offer_nn ..)

theorem solid_agree (p : Settings) (ν : ℕ) (σ τ : State m n) (h : Agree x s r) :
    solid p ν σ τ x s = solid p ν σ τ x r := by
  rw [solid,solid]
  refine congrArg (_ * ·) (prod_congr rfl fun a _ => ?_)
  by_cases ha : hit x a
  · rw [h a ha]
  simp [offer,ha]

theorem activated (h : solid p ν σ τ x s ≠ 0) :
    usable p ν σ τ x ∧ Straight p.T x s := by
  constructor
  · by_contra hf
    exact h (by rw [solid,bit_false hf,zero_mul,zero_mul])
  intro a ha
  apply thin_active (ε:=p.ε)
  by_contra hz
  apply h
  rw [solid,prod_eq_zero (mem_univ a) (by rw [offer,ite_eq_left ha,hz,Real.sqrt_zero,mul_zero]),
    mul_zero]

theorem solid_le (h : Stable p ν) (hm : 2*ν ≤ m) (hb : balanced σ τ q s) (x : Site n) :
    discount x q * solid p ν σ τ x s ≤ visits m ν p.t x s (σ x).val 1 q := by
  by_cases he : solid p ν σ τ x s = 0
  · rw [he,mul_zero]; exact visits_nn p.positive.le ..
  obtain ⟨hu,hs⟩ := activated he
  have ht := tube_of_balance hb hu hs
  have h₀ : discount x q ≤ tipFactor m ν x q ((σ x).val + delta x s) := by
    rcases q with _|⟨a,b⟩
    · exact le_rfl
    exact terminal_factor h hm hu.1 ht a b
  have h₁ : ∏ a, offer p 0 x 1 a (s a) ≤ flight m ν x s (σ x).val :=
    prod_le_prod₀ (fun _ _ => offer_nn ..) fun a _ => trail_lower h hm hu.1 ht a
  have h₂ : minimumStay p ν (σ x).val ≤ residence m ν p.t x s (σ x).val 1 := by
    simpa only [minimumStay,one_mul] using residence_lo ht zero_le_one m ν (σ x).val
  rw [solid,bit_true hu,one_mul,visits,adjusted,mul_comm (minimumStay ..),← mul_assoc,
    mul_comm (discount ..)]
  exact mul_le_mul (mul_le_mul h₁ h₀ (discount_nn ..) (flight_nn ..)) h₂
    (Real.exp_pos _).le (adjusted_nn ..)

theorem discount_away (hx : ¬ touches x q) : discount x q = 1 := by
  rcases q with _|⟨a,b⟩
  · rfl
  rw [touches,not_or] at hx
  simp [discount,hx]

theorem visits_away (hx : ¬ touches x q) (m ν : ℕ) (t v a : ℝ) (s : Script n d) :
    visits m ν t x s v a q = visits m ν t x s v a none := by
  rcases q with _|⟨y,z⟩
  · rfl
  rw [touches,not_or] at hx
  simp [visits,adjusted,tipFactor,hx]

end QXY.Bose
