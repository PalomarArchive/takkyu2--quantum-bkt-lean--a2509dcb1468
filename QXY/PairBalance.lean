module

public import QXY.Stencil
public import QXY.PairedScreen
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Pairing orientations bounds the discrepancy in any prefix by 43 even for arbitrarily long slots. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Mark

open QXY.Ray

variable {d : ℕ} {p q : Slot d} {I : Type} [Fintype I] {u : Event I}

def clockError (v : Slot d) (a : I) (u : Event I) := (earlier a v u:ℝ)-v.1*u.time

theorem short_error {N : ℕ} (h : p.1 ≤ N) (a : I) (ht : 0 ≤ u.time) (hv : u.time < 1) :
    -(N:ℝ)*u.time ≤ clockError p a u ∧ clockError p a u ≤ N*(1-u.time) := by
  have h₁ : (earlier a p u:ℝ) ≤ p.1 := by exact_mod_cast earlier_le ..
  have h₂ : (p.1:ℝ) ≤ N := by exact_mod_cast h
  unfold clockError
  constructor
  · linarith only [mul_le_mul_of_nonneg_right h₂ ht,Nat.cast_nonneg (α:=ℝ) (earlier a p u)]
  linarith only [h₁,mul_le_mul_of_nonneg_right h₂ (sub_nonneg.mpr hv.le)]

theorem larger_error (hp : Checked p) (he : PairOK p.1 q.1) (hl : 43 ≤ p.1)
    (a b : I) (ht : 0 ≤ u.time) (hu : u.time < 1) :
    |clockError p a u - clockError q b u| ≤ 43 := by
  rw [Checked] at hp
  unfold PairOK at he
  rcases le_or_gt p.1 64 with hh|hh
  · rw [ite_eq_left (by omega)] at hp
    have hv := hp.error a hl hh ht hu
    have hw := short_error (show q.1 ≤ 14 by omega) b ht hu
    push_cast at hw
    rw [abs_le]
    unfold clockError at *
    constructor <;> linarith
  rw [ite_eq_right (by omega)] at hp
  have hv := loose_error a hp ht hu
  have hw := short_error (show q.1 ≤ 0 by omega) b ht hu
  rw [abs_le]
  unfold clockError at *
  push_cast at hw
  constructor <;> linarith

theorem pair_error (hp : Checked p) (hq : Checked q) (he : PairOK p.1 q.1)
    (a b : I) (ht : 0 ≤ u.time) (hu : u.time < 1) :
    |clockError p a u - clockError q b u| ≤ 43 := by
  rcases le_or_gt 43 p.1 with h|h
  · exact larger_error hp he h a b ht hu
  rcases le_or_gt 43 q.1 with h'|h'
  · rw [abs_sub_comm]
    exact larger_error hq ((pair_swap ..).mp he) h' b a ht hu
  have h₁ := short_error (show p.1 ≤ 42 by omega) a ht hu
  have h₂ := short_error (show q.1 ≤ 42 by omega) b ht hu
  push_cast at h₁ h₂
  rw [abs_le]
  constructor <;> linarith

end QXY.Mark
