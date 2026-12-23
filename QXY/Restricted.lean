module

public import QXY.Scale
import Mathlib.Tactic.Linarith

/-! The nonzero-flow part, with a strict spectral margin at finite clock number. -/

@[expose] public section
noncomputable section

open Classical Matrix Finset Filter Topology

namespace QXY

variable {m n l p k N : ℕ} {c b r : ℝ}

def outTM (m p k : ℕ) (c : ℝ) : Mat (Record p k) ℂ :=
  Matrix.of fun i j => if flow i = 0 then 0 else TM m p k c 0 i j

theorem outTM_pow (m p k : ℕ) (c : ℝ) (hn : N ≠ 0) (i j : Record p k) :
    (outTM m p k c ^ N) i j = if flow i = 0 then 0 else (TM m p k c 0 ^ N) i j := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  clear hn
  induction a generalizing j with
  | zero => rw [pow_one,pow_one]; rfl
  | succ a ih =>
    rw [pow_succ,pow_succ (TM m p k c 0),Matrix.mul_apply,Matrix.mul_apply]
    by_cases he : flow i = 0
    · simp [ih,he]
    rw [ite_eq_right he]
    refine sum_congr rfl fun t _ => ?_
    rw [ih t,ite_eq_right he, outTM,Matrix.of_apply]
    by_cases ht : (TM m p k c 0 ^ (a+1)) i t = 0
    · rw [ht,zero_mul,zero_mul]
    rw [ite_eq_right (show flow t ≠ 0 by rwa [tm_flow_pow m ht])]

theorem outTM_star (m p k : ℕ) (c : ℝ) : (outTM m p k c).IsHermitian := by
  ext i j
  rw [conjTranspose_apply,outTM,Matrix.of_apply,Matrix.of_apply,apply_ite star,star_zero,
    (tm_star m p k c 0).apply i j]
  by_cases ht : TM m p k c 0 i j = 0
  · simp [ht]
  rw [tm_flow m ht]

theorem outTM_trace (m p k : ℕ) (c : ℝ) (hn : N ≠ 0) :
    (outTM m p k c ^ N).trace.re = otherW m p k c N := by
  rw [Matrix.trace,Complex.re_sum]
  refine sum_congr rfl fun i _ => ?_
  simp [diag_apply,outTM_pow m p k c hn,fluxWeight,apply_ite Complex.re]

theorem out_bound (hc : 0 ≤ c) (s : Scale m c r n l b) :
    ∀ᶠ k : ℕ in atTop, (outTM m l k c ^ side n).trace.re ≤ (b * Real.exp (-r))^side n := by
  let B := freeZ m c n l
  have hB : 0 < B := freeZ_pos ..
  have he : 2 * (B ^ 2 - freeZ m c (twice n) l) < (b * Real.exp (-r))^side n * B := by
    rw [mul_pow,← s.root,← Real.exp_nat_mul,mul_comm (side n:ℝ)]
    have hh := ratio_lower hc m n l
    rw [ratio,le_div_iff₀ (pow_pos hB 2)] at hh
    change _ * B^2 ≤ _ at hh
    change 2 * (B^2 - _) < B * _ * B
    linarith only [hh,mul_lt_mul_of_pos_right s.small (pow_pos hB 2),
      mul_nonneg (sq_nonneg (dropX m c n l)) (sq_nonneg B)]
  have ht := totalW_limit hc m n l
  have hx := totalW_limit hc m (twice n) l
  simp only [side_twice] at hx
  filter_upwards [ht.eventually_const_lt hB,
    (((ht.pow 2).sub hx).const_mul 2).eventually_lt (ht.const_mul _) he] with k hk h
  rw [outTM_trace m l k c (side_ne_zero _)]
  exact le_of_mul_le_mul_right ((otherW_bound s.even m l k c).trans h.le) hk

end QXY
