module

public import QXY.SlopeRule
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Soft cutoffs with variable stopping slope and order of the factorial moment. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Polar

structure Budget where
  N : ℕ
  K : ℕ
  r : ℕ
  y : ℝ
  W : ℝ
  active : 0 < r
  order : r ≤ K+1
  fit : K < N
  slope : 2 ≤ y
  body : y*((K:ℝ)+2) ≤ W+1
  gap : (y-1)*r ≤ W-N-(y-1)

namespace Budget

variable (P : Budget) {j b k : ℕ}

def quota := voucher P.r (ratioCost P.N (P.K+1) P.r)

theorem priced : 1 ≤ ratioCost P.N (P.K+1) P.r := ratio_ge P.order P.fit

theorem decreasing (k : ℕ) : Antitone (P.quota k) :=
  voucher_antitone (zero_le_one.trans P.priced) _ _

theorem nn (k j : ℕ) : 0 ≤ P.quota k j := voucher_nonneg ..

theorem basic : P.y*((P.K:ℝ)+1) ≤ P.W := by linarith [P.body,P.slope]

theorem stop (hk : k ≤ P.N) (hj : j ≤ k) (hb : (k:ℝ)+P.W-P.N-(P.y-1) ≤ P.y*j) :
    P.quota k j = 0 := by
  refine line_stop (W := P.W-(P.y-1)) P.slope hk hj ?_ ?_ P.order P.fit (by linarith)
  · push_cast; linarith [P.body]
  linarith [P.gap]

def roll : RollPlan P.N where
  valid b j := P.y*j+b ≤ P.W
  credit b := P.quota (P.N-b)
  play b := P.quota (P.N-(b+1))
  beginCost _ _ := voucher_le (zero_le_one.trans P.priced) ..
  stage _ _ _ _ := le_rfl
  paid _ _ _ _ he := False.elim (he rfl)
  future b hb j hj := by
    rw [show P.N-(b+1) = P.N-b-1 by omega]
    exact voucher_step P.active P.priced (by omega)
  fall _ _ j _ := P.decreasing _ (Nat.sub_le j 1)
  stop b hb j hj h := by
    have h₁ : P.quota (P.N-b) j = 0 := by
      refine P.stop (by omega) (by omega) ?_
      rw [Nat.cast_sub hb.le]
      linarith [P.slope]
    have h₂ : P.quota (P.N-(b+1)) (j-1) = 0 := by
      refine P.stop (by omega) (by omega) ?_
      rw [Nat.cast_sub hb,Nat.cast_succ]
      have hz : (j:ℝ)-1 ≤ ((j-1:ℕ):ℝ) := by
        rw [show (1:ℝ) = ((1:ℕ):ℝ) by simp]
        have he : (j:ℝ) ≤ ((j-1:ℕ):ℝ)+((1:ℕ):ℝ) := by exact_mod_cast (by omega : j ≤ j-1+1)
        linarith
      linarith [mul_le_mul_of_nonneg_left hz (zero_le_two.trans P.slope)]
    exact ⟨h₁,le_antisymm ((P.decreasing _ (Nat.sub_le _ 1)).trans h₂.le) (P.nn ..),Or.inr h₂⟩

def weight := P.quota P.N

theorem complete : EndsAt P.K P.weight := by
  refine fun j => ⟨P.nn ..,fun hj => ?_⟩
  exact err_paid (P.order.trans P.fit) P.order (by
    rw [mul_comm (j.choose P.r)]
    exact Nat.mul_le_mul le_rfl (Nat.choose_le_choose _ hj))

theorem le (j : ℕ) : P.weight j ≤ 1 := voucher_le (zero_le_one.trans P.priced) ..

def plan (D : ℕ) (h : P.N ≤ D) : HarvestPlan P.N P.K D where
  roll := P.roll
  upper _ := P.weight
  allowance k := k - (P.K:ℝ)
  base _ := le_rfl
  final _ _ _ _ := le_rfl
  step _ _ _ j hj :=
    mul_le_mul_of_nonneg_right (sub_le_sub_left (by exact_mod_cast hj) _) (P.complete j).1
  bound _ _ _ := P.complete
  pos _ h _ := sub_pos.mpr (by exact_mod_cast P.fit.trans h)
  fit := h
  valid j := (P.complete j).2

end Budget

end QXY.Polar
