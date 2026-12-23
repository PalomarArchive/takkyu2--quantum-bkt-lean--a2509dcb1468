module

public import QXY.StairTest
public import QXY.BudgetTest
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Conditions on each row of a finite table. The total intensity fee is shared among all rows. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Polar

open QXY.Mark QXY.Ray

structure Exposure where
  lo : ℝ
  a : ℝ
  P : Budget
  H : Fund P
  L : ℕ
  D : ℕ
  p : ℝ
  nonneg : 0 ≤ lo
  size : P.K ≤ 160
  halve : H.u = 1/2
  top : H.β ≤ 1
  tilt : H.η = 9/20
  price : Real.exp (96*(9/20)+29*Real.log 2-(455*lo^2-294/100)) ≤ H.C
  check : H.Check a (1/1000) p (5/8) D L
  box : ∀ {I : Type} (F : Mark.Field I), (∀ V, Ordered F V) →
    |F.c| ≤ a → F.h ≤ 1/1000 → H.Box F.weight

theorem fee_by_bits {l : ℝ} {k : ℕ}
    (h : 96*(9/20:ℝ)+29*0.693148-(455*l^2-294/100) ≤ k*0.693147) :
    Real.exp (96*(9/20)+29*Real.log 2-(455*l^2-294/100)) ≤ 2^k := by
  rw [← Real.le_log_iff_exp_le (by positivity),Real.log_pow]
  exact le_trans (by linarith [Real.log_two_lt_d9] :
    96*(9/20:ℝ)+29*Real.log 2-(455*l^2-294/100) ≤ k*0.693147)
    (mul_le_mul_of_nonneg_left (by linarith [Real.log_two_gt_d9]) (Nat.cast_nonneg _))

theorem blocks_ok {P : Budget} {H : Fund P} {a : ℝ} {t D L : ℕ} {l : List ℕ}
    (hu : H.u = 1/2) (hv : Band a (1/1000) (1/2) P.K P.N D)
    (hl : P.K ≤ L) (hd : L ≤ D)
    (hh : D*(1/2:ℝ) ≤ (D-(P.K:ℝ))*(5/8))
    (ht : D.descFactorial P.K * 1000^D ≤ levels t D 0 l * (2^(D-L) * L.descFactorial P.K))
    (hs : ReadySteps a (1/1000) t D 0 l) :
    H.Check a (1/1000) (levels t D 0 l/1000^D) (5/8) D L := by
  refine ⟨hu.symm ▸ hv,hl,hd,clock_test hu hl ht,by rw [hu]; norm_num,by rwa [hu],?_⟩
  intro I F S e t₀ c hx he hk hp
  exact step_levels hs c hx he hk hp

end QXY.Polar
