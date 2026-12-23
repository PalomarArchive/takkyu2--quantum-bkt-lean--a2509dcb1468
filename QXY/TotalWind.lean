module

public import QXY.JoinTime
public import QXY.Concat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Identify the full winding after recombining the two times. Its indicator is bounded by the curvature. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Ray

open Matrix

variable {m n : ℕ} {J β a c : ℝ}

def chargeWt (m : ℕ) (u : List (Arc n)) :=
  (chain m u).trace * bit (wind false u ≠ 0)

theorem stitched (z : Term n × Term n) (m : ℕ) (c a : ℝ) :
    splitTime c a z * chargeWt m (stitch z) =
      ∑ σ : State m n, ∑ τ, combined a c σ τ z * bit (wind false (stitch z) ≠ 0) := by
  rw [chargeWt,show chain m (stitch z) = _ from chain_append m (word z.1) (word z.2)]
  rw [sum_comm]
  simp only [trace,diag_apply,Matrix.mul_apply,splitTime,sum_mul,mul_sum,combined,stepEntry]
  refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
  ring

theorem passes_iff (z : Term n × Term n) :
    winds (wind false (word z.1)) (word z.2) ↔ wind false (stitch z) ≠ 0 := by
  have he : wind false (stitch z) = wind false (word z.1) + wind false (word z.2) := by
    simp [wind,stitch,decodeTape,word]
  rw [winds,he,add_comm,← Int.cast_add,Int.cast_ne_zero]

theorem stitch_sum (ha : 0 ≤ a) (hc : 0 ≤ c) (m n : ℕ) :
    HasSum (fun z : Term n × Term n => splitTime c a z * chargeWt m (stitch z))
      (observe a (exterior m n hc) (passed (exterior m n hc))) := by
  rw [observe_pairs ha hc]
  have h (σ τ : State m n) := ((combined_weight ha hc σ τ).mask
    (fun z => wind false (stitch z) ≠ 0)).sum.hasSum
  have he := hasSum_sum (s := univ) fun σ _ => hasSum_sum (s := univ) fun τ _ => h σ τ
  simp only [stitched]
  simpa only [passed,exterior,passes_iff] using he

theorem wind_series (ha : 0 ≤ a) (hc : 0 ≤ c) (m n : ℕ) :
    HasSum (fun u : List (Arc n) => poisson (c+a) u.length * chargeWt m u)
      (observe a (exterior m n hc) (passed (exterior m n hc))) :=
  shift_series (stitch_sum ha hc m n) ((stitch_push c a (Arc n)).test (chargeWt m))

theorem indicator_le (z : ℤ) : bit (z ≠ 0) ≤ (z:ℝ)^2 := by
  by_cases hz : z = 0
  · simp [hz,bit]
  have h : (1:ℤ) ≤ |z| := by rw [le_abs]; omega
  rw [bit_true hz,← sq_abs]
  exact one_le_pow₀ (by exact_mod_cast h)

theorem all_moment (hc : 0 ≤ β * J) (m n : ℕ) :
    HasSum (moment (n := n) m (β*J) false) (U m n J β false * Z m n J β) := by
  apply (List.equivSigmaTuple.symm.hasSum_iff).mp
  change HasSum (fun t : Term n => moment m (β*J) false (word t)) _
  rw [term_series (f := fun t => moment m (β*J) false (word t))
    (fun t => moment_nn hc m false (word t))]
  exact moment_sum hc m n false

theorem wind_le_U (ha : 0 ≤ a) (hc : 0 ≤ c) (he : a+c = β*J) (m n : ℕ) :
    observe a (exterior m n hc) (passed (exterior m n hc)) ≤
      U m n J β false * Z m n J β := by
  have ht : 0 ≤ β*J := he ▸ add_nonneg ha hc
  refine hasSum_le (fun u => ?_) (wind_series ha hc m n) (all_moment ht m n)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (indicator_le _) (closed_nn ht m u))
  rw [add_comm c a,he]
  simp only [closed,bare,wt,mul_one,factor_const,chargeWt,poisson,div_eq_mul_inv]
  exact le_of_eq (by ring)

end QXY.Ray
