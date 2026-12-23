module

public import QXY.Rays
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Identify both normalized integer sums with the analytic functions. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Pulse

open QXY.Ray QXY.Rough
namespace Sheet
variable (L : Sheet)

def wide := -Real.log (L.r / (L.s:ℝ))
def slim := -Real.log (L.u / (L.v:ℝ))

def primary := bellSum L.strong L.wide
def secondary := bellSum L.weak L.slim
def curve (x : ℝ) := L.primary x + L.secondary x

theorem curve_even (x : ℝ) : L.curve (-x) = L.curve x := by
  simp only [curve,primary,secondary,bellSum_even]

theorem curve_nn (x : ℝ) : 0 ≤ L.curve x :=
  add_nonneg (bellSum_nn ..) (bellSum_nn ..)

variable (H : L.Correct)
include H

theorem wide_pos : 0 < L.wide := by
  have hp := H.strongPos
  have hh : (L.r:ℝ) < L.s := by exact_mod_cast H.strongLt
  have hd : (0:ℝ) < _ := lt_of_le_of_lt (Nat.cast_nonneg _) hh
  exact neg_pos.mpr (Real.log_neg (by positivity) ((div_lt_one (by linarith)).mpr hh))

theorem slim_pos : 0 < L.slim := by
  have hp := H.weakPos
  have hh : (L.u:ℝ) < L.v := by exact_mod_cast H.weakLt
  have hd : (0:ℝ) < _ := lt_of_le_of_lt (Nat.cast_nonneg _) hh
  exact neg_pos.mpr (Real.log_neg (by positivity) ((div_lt_one (by linarith)).mpr hh))

theorem wide_exp : Real.exp (-L.wide) = L.r / (L.s:ℝ) := by
  have hr := H.strongPos
  have hs := Nat.zero_lt_of_lt H.strongLt
  rw [wide,neg_neg,Real.exp_log (by positivity)]

theorem slim_exp : Real.exp (-L.slim) = L.u / (L.v:ℝ) := by
  have hu := H.weakPos
  have hv := Nat.zero_lt_of_lt H.weakLt
  rw [slim,neg_neg,Real.exp_log (by positivity)]

omit H in
theorem collect {c : ℝ} (hc : 0 < c) (a b d f g : ℝ) (k : ℕ) :
    a * (b/c)^k * ((c*d)^k*f*g) = a*(f*g)*(b*d)^k := by
  rw [mul_pow,mul_pow,div_pow]
  field_simp

theorem primary_value (j : ℕ) :
    L.primary j * L.bulk j = Rough.moment j L.strong * L.first j := by
  have hs := Nat.zero_lt_of_lt H.strongLt
  rw [primary,bellSum,bulk,first,← rays_value _ H.strongOK,digits,
    mul_comm (-L.wide),← Nat.cast_pow,Real.exp_nat_mul,L.wide_exp H]
  simp only [Nat.cast_mul,Nat.cast_pow]
  exact collect (by positivity) _ _ _ _ _ _

theorem secondary_value (j : ℕ) :
    L.secondary j * L.bulk j = Rough.moment j L.weak * L.second j := by
  have hv := Nat.zero_lt_of_lt H.weakLt
  rw [secondary,bellSum,bulk,second,← rays_value _ H.weakOK,digits,
    mul_comm (-L.slim),← Nat.cast_pow,Real.exp_nat_mul,L.slim_exp H]
  simp only [Nat.cast_mul,Nat.cast_pow]
  rw [mul_comm (L.s:ℝ) (L.v:ℝ),mul_comm (L.s:ℝ) (L.u:ℝ)]
  exact collect (by positivity) _ _ _ _ _ _

theorem curve_bounds (j : ℕ) :
    L.floorAt j ≤ L.curve j * L.bulk j ∧ L.curve j * L.bulk j ≤ L.ceilAt j := by
  obtain ⟨l₁,u₁⟩ := tally_bounds H.strongOK j
  obtain ⟨l₂,u₂⟩ := tally_bounds H.weakOK j
  rw [floorAt,ceilAt,curve,add_mul,L.primary_value H,L.secondary_value H]
  simp only [Nat.cast_mul,Nat.cast_add] at u₁ u₂ ⊢
  exact ⟨add_le_add (mul_le_mul_of_nonneg_right l₁ (Nat.cast_nonneg _))
    (mul_le_mul_of_nonneg_right l₂ (Nat.cast_nonneg _)),
    add_le_add (mul_le_mul_of_nonneg_right u₁ (Nat.cast_nonneg _))
      (mul_le_mul_of_nonneg_right u₂ (Nat.cast_nonneg _))⟩

end Sheet

end QXY.Pulse
