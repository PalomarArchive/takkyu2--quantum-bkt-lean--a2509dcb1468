module

public import QXY.TallyBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A finite certificate for two distinct widths and a rational Poisson intensity. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Pulse

open QXY.Rough

structure Sheet where
  t : ℕ
  d : ℕ
  r : ℕ
  s : ℕ
  u : ℕ
  v : ℕ
  strong : List Node
  weak : List Node
  quality : ℕ
  peak : ℕ

namespace Sheet

variable (L : Sheet)

def top (j : ℕ) : ℕ → ℕ
  | 0 => L.t^j
  | k+1 => (j+(k+1)) * (k+1) * L.d^2 * top j k + L.t^(j+2*(k+1))

def bot (j k : ℕ) := denominator j k * L.d^(j+2*k)

def first (j : ℕ) := (L.r*L.v)^(j^2)
def second (j : ℕ) := (L.s*L.u)^(j^2)
def bulk (j : ℕ) := (L.s*L.v)^(j^2) * resolution * radix^j
def floorAt (j : ℕ) :=
  tally j L.strong * L.first j + tally j L.weak * L.second j
def ceilAt (j : ℕ) :=
  (tally j L.strong+L.strong.length)*L.first j +
  (tally j L.weak+L.weak.length)*L.second j

def row (j : ℕ) : Bool :=
  decide (L.ceilAt j * L.bot j 14 ≤ L.top j 14 * L.bulk j) &&
  (decide (42 < j) || decide ((L.quality-1)*(L.top j 14 + L.t^(j+28)) * L.bulk j ≤
     L.quality * L.floorAt j * L.bot j 14)) &&
  (decide (j < 48) || decide (L.ceilAt j * (j.factorial*L.d^j) ≤ L.t^j * L.bulk j)) &&
  (decide (36 < j) || decide (10000 * ((tally j L.weak+L.weak.length) * L.second j) ≤
    L.peak * (tally j L.strong * L.first j))) &&
  (decide (36 < j) || (if j = 0 then
    decide (4*(tally 1 L.strong + L.strong.length)^2 ≤ 5*(tally 0 L.strong * radix)^2)
    else decide (4 * (tally (j+1) L.strong + L.strong.length) * (tally j.pred L.strong + L.strong.length)
      ≤ 5 * (tally j L.strong)^2)))

def scan (a : ℕ) : ℕ → Bool
  | 0 => true
  | k+1 => L.row (a+k) && scan a k

theorem scanned {a k j : ℕ} (h : L.scan a k = true) (ha : a ≤ j) (hb : j < a+k) :
    L.row j = true := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [scan,Bool.and_eq_true] at h
    rcases eq_or_ne j (a+k) with rfl|he
    · exact h.1
    exact ih h.2 (by omega)

end Sheet

end QXY.Pulse
