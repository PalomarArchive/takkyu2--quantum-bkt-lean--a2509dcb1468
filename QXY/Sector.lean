module

public import QXY.EvenTrace
import Mathlib.Tactic.Linarith

/-! Opposite flow sectors have equal weights, including in odd transverse size. -/

@[expose] public section
noncomputable section

open Classical Matrix Finset

namespace QXY

variable {m p k N : ℕ} {c : ℝ}

def sector (m p k : ℕ) (c : ℝ) (N : ℕ) (r : ℤ) :=
  ∑ i, if flow i = r then fluxWeight m p k c N i else 0

def totalW (m p k : ℕ) (c : ℝ) (N : ℕ) := ∑ i, fluxWeight m p k c N i

def otherW (m p k : ℕ) (c : ℝ) (N : ℕ) :=
  ∑ i, if flow i = 0 then 0 else fluxWeight m p k c N i

theorem sector_neg (m p k N : ℕ) (c : ℝ) (r : ℤ) :
    sector m p k c N (-r) = sector m p k c N r := by
  unfold sector
  rw [← Equiv.sum_comp (inverseRecord p k)]
  simp only [flow_inverse,neg_inj,fluxWeight_inverse]

theorem sector_le (hn : Even N) (m p k : ℕ) (c : ℝ) (r : ℤ) :
    sector m p k c N r ≤ totalW m p k c N := by
  refine sum_le_sum fun i _ => ?_
  split
  · exact le_rfl
  · exact fluxWeight_nn hn m c i

theorem sector_pair (hn : Even N) {r : ℤ} (hr : r ≠ 0) {a : ℤ → ℝ}
    (ha : ∀ z, 0 ≤ a z) (hb : 1 ≤ a r) (he : a (-r) = a r) (m p k : ℕ) (c : ℝ) :
    2 * sector m p k c N r ≤ ∑ i, fluxWeight m p k c N i * a (flow i) := by
  rw [two_mul, ← sector_neg m p k N c r]
  conv_lhs => rhs; rw [sector_neg]
  unfold sector
  rw [← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  have h := fluxWeight_nn hn m c i
  by_cases h₁ : flow i = -r
  · rw [ite_eq_left h₁,ite_eq_right (show flow i ≠ r by omega),add_zero,h₁,he]
    exact le_mul_of_one_le_right h hb
  rw [ite_eq_right h₁,zero_add]
  split
  · rename_i e; rw [e]; exact le_mul_of_one_le_right h hb
  · exact mul_nonneg h (ha _)

theorem doubled_weight (hn : Even N) (m : ℕ) (c : ℝ) (i : Record p k) :
    fluxWeight m p k c (2*N) i ≤ fluxWeight m p k c N i * sector m p k c N (flow i) := by
  rw [fluxWeight,mul_comm 2 N,pow_mul,diag_square ((tm_star m p k c 0).pow N),
    sector,Finset.mul_sum]
  refine sum_le_sum fun j _ => ?_
  split
  · exact diag_even_bound (tm_star m p k c 0) hn i j
  · rename_i he
    rw [not_ne_iff.mp (mt (tm_flow_pow m) he), norm_zero, zero_pow (by decide : 2 ≠ 0),mul_zero]

theorem fluxLoss_double (hn : Even N) (m p k : ℕ) (c : ℝ) :
    2 * fluxLoss m p k c (2*N) ≤ fluxLoss m p k c N ^ 2 := by
  rw [sq]
  conv_lhs => rw [fluxLoss,Finset.mul_sum]
  conv_rhs => lhs; rw [fluxLoss]
  rw [sum_mul]
  refine sum_le_sum fun i _ => ?_
  rcases miss_gap (flow i) with he|he
  · simp [he]
  have hne : flow i ≠ 0 := fun e => by rw [e,miss_zero] at he; norm_num at he
  have h := sector_pair hn hne miss_nn he (miss_neg _) m p k c
  have hm := miss_nn (flow i)
  have hb := mul_le_mul_of_nonneg_right (doubled_weight hn m c i) hm
  have hd := mul_le_mul_of_nonneg_left h (mul_nonneg (fluxWeight_nn hn m c i) hm)
  unfold fluxLoss
  linarith only [hb,hd]

theorem otherW_bound (hn : Even N) (m p k : ℕ) (c : ℝ) :
    otherW m p k c N * totalW m p k c N ≤
      2 * (totalW m p k c N ^ 2 - totalW m p k c (2*N)) := by
  rw [sq]
  conv_rhs => arg 2; lhs; lhs; rw [totalW]
  conv_rhs => arg 2; rhs; rw [totalW]
  rw [otherW,sum_mul,sum_mul, ← sum_sub_distrib,mul_sum]
  refine sum_le_sum fun i _ => ?_
  have hw := fluxWeight_nn hn m c i
  have hd := doubled_weight hn m c i
  split
  · rw [zero_mul]
    exact mul_nonneg (by norm_num) (sub_nonneg.mpr (hd.trans
      (mul_le_mul_of_nonneg_left (sector_le hn m p k c _) hw)))
  · rename_i he
    have h := sector_pair hn he (a := fun _ => 1) (fun _ => zero_le_one) le_rfl rfl m p k c
    simp only [mul_one] at h
    change _ ≤ totalW m p k c N at h
    linarith only [hd,mul_le_mul_of_nonneg_left h hw]

end QXY
