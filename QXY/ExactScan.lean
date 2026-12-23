module

public import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Integer arithmetic for the moment certificate, with one-sided rounding of reciprocal powers. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Rough

abbrev Node := ℕ × ℕ

def radix : ℕ := 10^20
def resolution : ℕ := 10^540
def denominator (j k : ℕ) : ℕ := (j+k).factorial * k.factorial

def tally (j : ℕ) : List Node → ℕ
  | [] => 0
  | (u,c)::l => c*u^j + c*radix^(2*j)/u^j + tally j l

def valid (l : List Node) := l.all (fun r => decide (radix ≤ r.1 ∧ r.1 ≤ radix*2000000000))

end QXY.Rough
