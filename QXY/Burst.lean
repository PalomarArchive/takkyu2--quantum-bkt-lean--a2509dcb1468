module

public import QXY.Observe
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! If all requested sites see crowded clocks, at least half the total demand is paid on incident arcs. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Ray

variable {n K : ℕ} {x : Site n} {u : List (Arc n)} {S : Finset (Site n)}

def Crowded (K : ℕ) (u : List (Arc n)) (x : Site n) :=
  ¬∀ a, hit x a → frequency a u ≤ K

def loadOn (S : Finset (Site n)) (u : List (Arc n)) : ℝ :=
  ∑ a ∈ incident S, (frequency a u:ℝ)

theorem hit_weight (S : Finset (Site n)) (a : Arc n) :
    (∑ x ∈ S, bit (hit x a)) ≤ 2 := by
  have he (x : Site n) : bit (hit x a) ≤ bit (x = src a) + bit (x = dst a) := by
    by_cases h : x = src a <;> by_cases e : x = dst a <;> norm_num [bit,hit,h,e,src_ne_dst,(src_ne_dst a).symm]
  refine (sum_le_sum_of_subset_of_nonneg (subset_univ S)
    (f := fun x => bit (hit x a)) (fun _ _ _ => bit_nn _)).trans ?_
  refine (sum_le_sum fun x _ => he x).trans ?_
  rw [sum_add_distrib]
  have hg (v : Site n) : (∑ x, bit (x = v)) = 1 := by
    rw [sum_eq_single_of_mem v (mem_univ _) (fun _ _ h => bit_false h),bit_true rfl]
  rw [hg,hg]; norm_num

theorem paid (hx : x ∈ S) (h : Crowded K u x) :
    (K:ℝ) ≤ ∑ a ∈ incident S, bit (hit x a) * (frequency a u:ℝ) := by
  unfold Crowded at h
  push Not at h
  obtain ⟨a,ha,hb⟩ := h
  have hi : a ∈ incident S := by
    rw [incident,mem_filter]
    refine ⟨mem_univ _,?_⟩
    rcases ha with h|h
    · exact .inl (h ▸ hx)
    exact .inr (h ▸ hx)
  refine le_trans ?_ (single_le_sum (f := fun a => bit (hit x a)*(frequency a u:ℝ))
    (fun _ _ => mul_nonneg (bit_nn _) (Nat.cast_nonneg _)) hi)
  rw [bit_true ha,one_mul]
  exact_mod_cast hb.le

theorem crowded_load (h : ∀ x ∈ S, Crowded K u x) :
    (K:ℝ)/2*S.card ≤ loadOn S u := by
  have ht := sum_le_sum fun x hx => paid hx (h x hx)
  rw [sum_const,nsmul_eq_mul,sum_comm] at ht
  have hg : (∑ a ∈ incident S, ∑ x ∈ S, bit (hit x a) * (frequency a u:ℝ)) ≤
      2 * loadOn S u := by
    rw [loadOn,mul_sum]
    exact sum_le_sum fun a _ => by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right (hit_weight S a) (Nat.cast_nonneg _)
  linarith

theorem load_cons (S : Finset (Site n)) (a : Arc n) (u : List (Arc n)) :
    loadOn S (a::u) = bit (a ∈ incident S) + loadOn S u := by
  simp only [loadOn,frequency,List.map_cons,List.sum_cons,Nat.cast_add,sum_add_distrib]
  congr 1
  simp [bit]

end QXY.Ray
