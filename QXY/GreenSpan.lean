module

public import QXY.GreenProfile
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Lower bound on the accumulated height via telescoping and a logarithmic trapezoid bound. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Rings

open QXY.Ray

variable {m h r n : ℕ} {x y : Plane} {z a b L : ℝ} {i j : ℕ} {v : ℕ → ℝ}

theorem log_trap (ha : 0 < a) :
    Real.log (a+1)-Real.log a ≤ 1/a + (1/(2*(a+1))-1/(2*a)) := by
  have hp : 1 ≤ (a+1)/a := (one_le_div ha).mpr (by linarith)
  rw [← Real.log_div (by positivity) ha.ne']
  refine (Real.self_le_sinh_iff.mpr (Real.log_nonneg hp)).trans_eq ?_
  rw [Real.sinh_eq,Real.exp_neg,Real.exp_log (by positivity)]
  field_simp
  ring

theorem spacing_log (ha : 0 < a) :
    Real.log (a+1)-Real.log a + (1/(8*(a+1)^2)-1/(8*a^2)) ≤ spacing a := by
  refine (add_le_add (log_trap ha) le_rfl).trans ?_
  unfold spacing
  field_simp
  apply sub_nonneg.mp
  ring_nf
  positivity

def primitive (a : ℝ) := 1/(3*a^3) + 1/a^4

theorem primitive_step (ha : 0 < a) : primitive (a+1) - primitive a ≤ -(1/a^4) := by
  unfold primitive
  field_simp
  apply sub_nonneg.mp
  ring_nf
  positivity

def potential (r h a : ℝ) :=
  24/19*Real.log a + 1/(8*a^2) +
    5/19*(-1/(2*a)-a*(a-1)/(2*h^2) + r^3*primitive a)

theorem potential_step (hr : 1 ≤ r) (hm : r ≤ m) (h : ℕ) :
    potential r h (↑(m+1:ℕ)) - potential r h m ≤ credit (wedge r h) m := by
  have hp : (0:ℝ) < m := Nat.cast_pos.mpr (by omega)
  have ht := mul_le_mul_of_nonneg_left (primitive_step hp) (pow_nonneg (Nat.cast_nonneg (α:=ℝ) r) 3)
  have hw : dip r h m ≤ wedge r h m := le_max_right ..
  have hi := mul_le_mul_of_nonneg_left hw hp.le
  have h₁ := spacing_log hp
  have h₂ := log_trap hp
  have hh : (m:ℝ)*dip r h m =
      15/38*(1/(m:ℝ)-m/(h:ℝ)^2-(r:ℝ)^3*(1/(m:ℝ)^4)) := by
    unfold dip
    rw [mul_left_comm,mul_sub,mul_sub (m:ℝ),mul_left_comm (m:ℝ) ((r:ℝ)^3)]
    rw [show (m:ℝ)*(1/(m:ℝ)^5)=1/(m:ℝ)^4 by field_simp,
      show (m:ℝ)*(1/(m:ℝ)^2)=1/(m:ℝ) by field_simp]
    ring
  rw [hh] at hi
  rw [potential,potential,credit,Nat.cast_add_one]
  simp only [div_eq_mul_inv,mul_inv_rev] at hi h₁ h₂ ht ⊢
  linarith only [hi,h₁,h₂,ht]

def gapFee (a : ℝ) := 5/19*(5/6+1/(2*a))+1/(8*a^2)

theorem outer_lower (ha : 0 < a) (b : ℝ) (hb : 0 ≤ b) :
    24/19*Real.log a - 5/38 ≤ potential b a a := by
  have hh : -1/(2*a)-a*(a-1)/(2*a^2) = -1/2 := by field_simp; ring
  rw [potential,hh]
  have hn : 0 ≤ b^3 * primitive a := by unfold primitive; positivity
  linarith only [hn,show 0 ≤ 1/(8*a^2) by positivity]

theorem inner_upper (ha : 1 ≤ a) (b : ℝ) :
    potential a b a ≤ 24/19*Real.log a + gapFee a - 5/38 := by
  have hp : 0 < a := by linarith
  have hh : a^3*primitive a = 1/3+1/a := by unfold primitive; field_simp
  have hn := div_nonneg (mul_nonneg hp.le (sub_nonneg.mpr ha)) (show 0 ≤ 2*b^2 by positivity)
  rw [potential,hh,gapFee]
  simp only [div_eq_mul_inv,mul_inv_rev] at hn ⊢
  linarith only [hn]

theorem wedge_span (hr : 1 ≤ r) (hh : r < h) :
    24/19*Real.log ((h:ℝ)/r) - gapFee r ≤ spanSum r h (wedge r h) := by
  have ht : (1:ℝ) ≤ r := by exact_mod_cast hr
  have hv : (0:ℝ) < r := by linarith
  have he : (0:ℝ) < h := hv.trans (Nat.cast_lt.mpr hh)
  have hs : potential r h h - potential r h r ≤ spanSum r h (wedge r h) := by
    rw [← sum_Ico_sub (fun i : ℕ => potential r h i) hh.le]
    exact sum_le_sum fun i hi => potential_step hr (mem_Ico.mp hi).1 _
  rw [Real.log_div he.ne' hv.ne']
  linarith only [hs,outer_lower he _ hv.le,inner_upper ht h]

end QXY.Rings
