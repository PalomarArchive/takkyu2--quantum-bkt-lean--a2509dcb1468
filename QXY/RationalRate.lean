module

public import QXY.Ledger
public import QXY.BesselPolynomial
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Turn the integer recurrence into the corresponding finite Bessel sum. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Pulse

open QXY.Ray QXY.Rough
namespace Sheet
variable (L : Sheet)

def rate : ℝ := L.t / (L.d:ℝ)
def term (j k : ℕ) := poisson L.rate (j+k) * poisson L.rate k
def prefixSum (j k : ℕ) := ∑ i ∈ range (k+1), L.term j i

variable (hd : 0 < L.d)
include hd

theorem bot_pos (j k : ℕ) : 0 < (L.bot j k:ℝ) := by
  have hh := denom_pos j k
  rw [bot,Nat.cast_mul,Nat.cast_pow]
  positivity

theorem term_spec (j k : ℕ) :
    L.term j k * L.bot j k = (L.t:ℝ)^(j+2*k) := by
  rw [bot,Nat.cast_mul,Nat.cast_pow,two_mul,← Nat.add_assoc j,pow_add (L.d:ℝ) (j+k),pow_add (L.t:ℝ) (j+k),
    term,denominator,Nat.cast_mul,poisson,poisson,rate,div_pow,div_pow]
  field_simp

omit hd in
theorem bot_step (j k : ℕ) : L.bot j (k+1) =
    (j+(k+1)) * (k+1) * L.d^2 * L.bot j k := by
  rw [bot,bot,denom_step,show j+2*(k+1)=j+2*k+2 by omega,pow_add]
  ring

theorem prefixSum_spec (j k : ℕ) : L.prefixSum j k * L.bot j k = L.top j k := by
  induction k with
  | zero => simpa [prefixSum,top] using L.term_spec hd j 0
  | succ k ih =>
    rw [prefixSum,sum_range_succ,add_mul,L.term_spec hd,top,Nat.cast_add,
      Nat.cast_mul,← ih,← prefixSum,L.bot_step]
    push_cast
    ring

omit hd in
theorem term_step (j k : ℕ) :
    L.term j (k+1) * ((j:ℝ)+(k+1)) * (k+1) = L.rate^2*L.term j k := by
  rw [term,poisson,poisson,term,poisson,poisson,← Nat.add_assoc j,
    Nat.factorial_succ,Nat.factorial_succ,pow_succ,pow_succ]
  push_cast
  field_simp
  ring

end Sheet

end QXY.Pulse
