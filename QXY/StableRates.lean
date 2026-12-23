module

public import QXY.Stable
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The joint bound on defects decays fast enough for the square size at each step. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Rough

open QXY.Ray

def target (k : ℕ) (i : Scale) : ℝ := 1/(262144 * ((2:ℝ)^k)^4 * i.r^2)

theorem target_nn (k : ℕ) (i : Scale) : 0 ≤ target k i := by unfold target; positivity

variable {k : ℕ} {i : Scale}

theorem ticket_id (k : ℕ) : (ticket (2*k+10)).prob = 1/(1024*((2:ℝ)^k)^2) := by
  change ((2:ℝ)^(2*k+10))⁻¹ = _
  rw [pow_add,Nat.mul_comm 2 k,pow_mul,mul_comm,one_div]
  norm_num

theorem Stable.rate (h : Stable k i) :
    ((ticket (2*k+10)).prob+((2*h.jump.d+1:ℝ)^2)*target k i)*target k i ≤
      target (k+1) (successor k i) := by
  have hp : 0 < (i.r:ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le (by decide : 0 < 32) h.radius
  have hq : 0 < (2:ℝ)^k := by positivity
  have ht : 2*(h.jump.d:ℝ)+1 ≤ 9 * ((2:ℝ)^k*i.r) := by
    have ha : 1 ≤ modulus k i := by have := h.factor; have := h.radius; omega
    have hb : (1:ℝ) ≤ (2:ℝ)^k*i.r := by exact_mod_cast ha
    change 2*((↑(4*modulus k i:ℕ)):ℝ)+1 ≤ _
    unfold modulus
    push_cast
    linarith
  have hh := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) ht 2) (target_nn k i)
  refine (mul_le_mul_of_nonneg_right (add_le_add_right hh _) (target_nn k i)).trans ?_
  rw [ticket_id,target,target,successor,pow_succ (2:ℝ) k]
  simp only [modulus,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  field_simp
  norm_num

theorem Stable.size (h : Stable k i) : (2*(i.r:ℝ))^2 * target k i ≤ 1/2 := by
  have hp : 0 < (i.r:ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le (by decide : 0 < 32) h.radius
  have ht : 1 ≤ ((2:ℝ)^k)^4 := one_le_pow₀ (one_le_pow₀ (by norm_num))
  unfold target
  rw [mul_one_div,div_le_div_iff₀ (by positivity) (by norm_num)]
  nlinarith [mul_le_mul_of_nonneg_right ht (sq_nonneg (i.r:ℝ))]

end QXY.Rough
