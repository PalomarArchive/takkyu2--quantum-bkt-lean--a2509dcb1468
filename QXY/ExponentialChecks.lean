module

public import QXY.PositiveChecks
public import QXY.MeterShape
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Rational exponential majorant from a symmetric logarithmic chord. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Cascade

open QXY.Mark QXY.Ray QXY.Polar

variable {I : Type} {S T A B : Finset I} {i j : I} {w f g e d : I → ℝ} {b : I → I → ℝ}
    {m l : ℕ} {x y z : ℝ}
variable {M u r p a v D R : ℝ} {q φ ψ : Finset I → ℝ} {F : Mark.Field I}
  {t : I → ℝ} {k : I}
open Real
variable {W G C P V H L U : ℝ}

variable {N J K D₀ m₀ k₀ : ℕ} {a₀ : ℝ}
variable {A' B' C' X Y Z : RQ} {a₁ a₂ b₁ b₂ : ℝ}

theorem exp_symmetric (hx : 0 ≤ x) (hy : x < y) :
    exp (2*x/y) ≤ (y+x)/(y-x) := by
  have hz := exp_le_exp.mpr (log_gap hx hy)
  rwa [exp_sub,exp_log (by linarith : 0 < y+x),exp_log (by linarith : 0 < y-x)] at hz

theorem exp_quotient {n d k : ℕ} (hx : x ≤ (n:ℝ)/d) (hd : 0 < d) (hk : 0 < k)
    (he : n < 2*k*d) :
    exp x ≤ (↑((2*k*d+n)^k):ℝ)/↑((2*k*d-n)^k) := by
  have hn : (n:ℝ) < 2*k*d := by exact_mod_cast he
  have hp := exp_symmetric (Nat.cast_nonneg _) hn
  have hh := pow_le_pow_left₀ (exp_pos _).le hp k
  rw [← exp_nat_mul,show (k:ℝ)*(2*n/(2*k*d))=n/d by field_simp,div_pow] at hh
  rw [Nat.cast_pow,Nat.cast_pow,Nat.cast_sub he.le]
  push_cast
  exact (exp_le_exp.mpr hx).trans hh

namespace RQ

def powerExp (X : RQ) (k : ℕ) : RQ :=
  let n := X.up 100000000
  let b := 2*k*100000000
  ⟨(b+n)^k, if 0 < X.den ∧ 0 < k ∧ n < b then (b-n)^k else 0⟩

def boundExp (X : RQ) := X.powerExp 32

theorem Above.powerExp (hx : X.Above x) (k : ℕ) : (X.powerExp k).Above (exp x) := by
  intro h
  change 0 < if 0 < X.den ∧ 0 < k ∧ X.up 100000000 < 2*k*100000000
    then (2*k*100000000-X.up 100000000)^k else 0 at h
  split at h
  next hh =>
    have he := (hx hh.1).2.trans (X.up_bound 100000000 (by decide) hh.1)
    refine ⟨(exp_pos _).le,?_⟩
    simp only [value,RQ.powerExp,ite_eq_left hh]
    exact exp_quotient he (by decide) hh.2.1 hh.2.2
  exact False.elim (lt_irrefl _ h)

theorem Is.expBound (hx : X.Is x) : X.boundExp.Above (exp x) := hx.above.powerExp 32

end RQ

end QXY.Cascade
