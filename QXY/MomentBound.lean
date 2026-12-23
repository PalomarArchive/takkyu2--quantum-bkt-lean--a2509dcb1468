module

public import QXY.High
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Uniform exponential integrability of the winding, at every fixed temperature. -/

@[expose] public section
noncomputable section

open Classical Finset Matrix NormedSpace

namespace QXY

variable {m n : ℕ} {J β : ℝ}

def tiltCost (m : ℕ) (J β : ℝ) := Real.exp (4 * (β * J) * cap m ^ 2)

theorem tiltCost_pos (m : ℕ) (J β : ℝ) : 0 < tiltCost m J β := Real.exp_pos _

theorem tilt_trace (hJ : 0 ≤ J) (hβ : 0 ≤ β) (m : ℕ) {f : Arc n → ℝ} (hf : SmallFlux f) :
    (exp (gen m n (amplified (β*J) f [])) * 1).trace ≤ tiltCost m J β * Z m n J β := by
  have he := insertion (one_bound (State m n)) zero_le_one (gen m n (amplified (β*J) f []))
  rw [symm_gen, one_mul] at he
  have hc := mul_nonneg hβ hJ
  refine he.trans ((gen_cost m n J β (amplified_ge hc hf []) (even_rev _)).trans ?_)
  apply mul_le_mul_of_nonneg_right _ (Z_pos hJ hβ m n).le
  apply Real.exp_le_exp.mpr
  exact mul_le_mul_of_nonneg_right (by simpa using total_cost hc hf []) (sq_nonneg _)

theorem abs_tilt {g : List (Arc n) → ℝ} {r y : ℝ} (hJ : 0 ≤ J) (hβ : 0 ≤ β)
    (hr : 0 ≤ r) (m : ℕ) (i : Bool)
    (hs : HasSum (fun l => level l g) y)
    (h : ∀ u, g u ≤ r * (closed m (β*J) u * Real.exp |(wind i u:ℝ)|)) :
    y ≤ 2 * r * tiltCost m J β * Z m n J β := by
  let w (b : Bool) := amplified (n := n) (β*J) (uniformFlux i b) []
  have hc := mul_nonneg hβ hJ
  have hp (u : List (Arc n)) (b : Bool) : 0 ≤ r * wt (w b) (1 : Op m n) u :=
    mul_nonneg hr (wt_nn (amplified_nn hc _ _) positive_one u)
  have hu (u : List (Arc n)) : g u ≤ ∑ b, r * wt (w b) (1 : Op m n) u := by
    by_cases ht : (chain m u).trace = 0
    · refine (h u).trans ?_
      simp only [closed, bare, wt, mul_one, ht, mul_zero, zero_mul]
      simp
    obtain ⟨b,hb⟩ := field_select i u (fun f => closed_transfer f ht)
    refine (h u).trans (le_trans ?_ (single_le_sum (fun b _ => hp u b) (mem_univ b)))
    rw [← hb, closed]
    have e := marked_word hc (one_bound (State m n)).1 (uniformFlux i b) (List.nodup_nil)
      (List.nil_subset u)
    rw [List.length_nil, pow_zero, one_mul] at e
    exact mul_le_mul_of_nonneg_left e hr
  have hsum : y ≤ ∑ b, r * (exp (gen m n (w b)) * 1).trace := by
    refine hasSum_le ?_ hs (hasSum_sum (s := univ) fun b _ =>
      (level_sum (w b) (1 : Op m n)).mul_left r)
    intro l
    simp only [level,Finset.mul_sum]
    rw [sum_comm (s := (univ : Finset Bool))]
    exact sum_le_sum fun _ _ => hu _
  refine hsum.trans ((sum_le_sum fun b _ =>
    mul_le_mul_of_nonneg_left (tilt_trace hJ hβ m (uniform_small n i b)) hr).trans_eq ?_)
  rw [sum_const, card_univ, Fintype.card_bool, nsmul_eq_mul, Nat.cast_ofNat]
  ring

theorem U_uniform (hJ : 0 ≤ J) (hβ : 0 ≤ β) (m n : ℕ) (i : Bool) :
    U m n J β i ≤ 8 * tiltCost m J β := by
  have hc := mul_nonneg hβ hJ
  apply le_of_mul_le_mul_right _ (Z_pos hJ hβ m n)
  have he := abs_tilt hJ hβ (by norm_num : (0:ℝ) ≤ 4) m i
    (moment_sum hc m n i) (fun u => by
      rw [moment, mul_left_comm (4:ℝ)]
      exact mul_le_mul_of_nonneg_left (sq_exp _) (closed_nn hc _ _))
  norm_num at he
  exact he

end QXY
