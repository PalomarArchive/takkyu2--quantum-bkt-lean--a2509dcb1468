module

public import QXY.BoseBoost
public import QXY.Observe
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Charge each exceptional site once, either to the hopping count or to the local residence time. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Bose

open QXY.Ray

variable {n m ν d : ℕ} {p : Settings} {S : Finset (Site n)} {s : Script n d}

theorem relaxed_time (S : Finset (Site n)) (p : Settings) (x : Site n) (s : Script n d)
    (v : ℝ) (m ν : ℕ) :
    residence m ν p.t x s v 1 ≤ residence m ν p.t x s v (relaxed S x) := by
  have ht := p.positive.le
  obtain ⟨ha,hb⟩ := relaxed_bound S x
  unfold residence
  refine mul_le_mul_of_nonneg_left (Summable.tsum_le_tsum ?_
    (pause_summable ht zero_le_one ..) (pause_summable ht (by linarith : 0 ≤ relaxed S x) ..))
    (rebate_pos ..).le
  intro r
  refine mul_le_mul_of_nonneg_left ?_ (clock_nn ht r)
  unfold pause
  refine prod_le_prod₀ (fun _ _ => diag_nn ..) (fun i _ =>
    mul_le_mul_of_nonneg_left (max_le_max le_rfl (sub_le_sub_left
      (mul_le_mul_of_nonneg_right hb (sq_nonneg _)) _)) (by positivity))

theorem scarce_product (h : Stable p ν) {σ : State m n}
    (he : ∀ x ∈ S, ¬ typical p ν σ s x) :
    Real.exp ((p.K:ℝ)/2*(S.filter fun x => Few p.K x s).card) *
      (∏ x, visits m ν p.t x s (σ x).val 1 none) ≤
      ∏ x, visits m ν p.t x s (σ x).val (relaxed S x) none := by
  let U := S.filter fun x => Few p.K x s
  let f := fun x => if x ∈ U then (p.K:ℝ)/2 else 0
  have hf : (p.K:ℝ)/2*U.card = ∑ x, f x := by
    rw [show ∑ x, f x = ∑ _ ∈ U, (p.K:ℝ)/2 by unfold f; rw [sum_ite_mem,univ_inter],
      sum_const,nsmul_eq_mul,mul_comm]
  rw [hf,Real.exp_sum,← prod_mul_distrib]
  refine prod_le_prod₀ (fun _ _ => mul_nonneg (Real.exp_pos _).le (visits_nn p.positive.le ..))
    (fun x _ => ?_)
  rw [visits,visits,mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (adjusted_nn ..)
  dsimp [f]
  split
  · rename_i hx
    obtain ⟨hx,hfew⟩ := mem_filter.mp hx
    rw [relaxed,ite_eq_left hx]
    exact stay_far h (σ x) (fun hv => he x hx ⟨hv,hfew⟩) hfew
  rw [Real.exp_zero,one_mul]
  exact relaxed_time ..

theorem crowded_product (p : Settings) (S : Finset (Site n)) (s : Script n d) :
    (p.K:ℝ)/2 * (S.filter fun x => ¬ Few p.K x s).card ≤ loadOn S (reading s) := by
  refine (crowded_load (u:=reading s) ?_).trans ?_
  · intro x hx
    simpa only [Crowded,frequency_reading,Few] using (mem_filter.mp hx).2
  · apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => Nat.cast_nonneg _)
    intro a ha
    simp only [incident,mem_filter,mem_univ,true_and] at *
    exact ha.imp And.left And.left

theorem untypical_weight (h : Stable p ν) {σ : State m n} (τ : State m n)
    (he : ∀ x ∈ S, ¬ typical p ν σ s x) :
    Real.exp ((p.K:ℝ)/2 * S.card) * siteMass p ν σ τ none s ≤
      seen ν p.t (relaxed S) (speedUp 1 S) none σ τ s := by
  have hc := crowded_product p S s
  have hs := scarce_product h he
  let k := (p.K:ℝ)/2
  have hh : k*S.card ≤ loadOn S (reading s) + k*(S.filter fun x => Few p.K x s).card := by
    have hf := congrArg (Nat.cast (R:=ℝ))
      (card_filter_add_card_filter_not (s:=S) (fun x => Few p.K x s))
    rw [Nat.cast_add] at hf
    rw [← hf,mul_add,add_comm]
    exact add_le_add_left hc _
  have hp := Real.exp_le_exp.mpr hh
  rw [Real.exp_add] at hp
  have h₀ : 0 ≤ siteMass p ν σ τ none s := seen_nn p.positive.le (default_env n) ..
  refine le_trans (mul_le_mul_of_nonneg_right hp h₀) ?_
  rw [mass_eq,seen,speed_factor,show factor (fun _ => (1:ℝ)) (reading s) = 1 from unit_factors _,
    mul_one,mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  rw [← mul_assoc,mul_left_comm]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs ((law_weight p.positive.le _).nn _))
    (bit_nn _)

theorem untypical_total (h : Stable p ν) (E : Background m n) (S : Finset (Site n)) (d : ℕ) :
    Real.exp ((p.K:ℝ)/2*S.card) *
      (∑' z : Ray.Trial E d, process p ν E none z * bit (AllIn (irregular p ν E) S z)) ≤
    ∑' z : Ray.Trial E d, joint ν p.t (relaxed S) (speedUp 1 S) none E z := by
  have hm := (process_weight p ν E none d).mask (AllIn (irregular p ν E) S)
  have ht := joint_weight p.positive.le (boosted_env S) ν none E d
  refine hasSum_le (fun z => ?_) (hm.sum.hasSum.mul_left _) ht.sum.hasSum
  by_cases hz : AllIn (irregular p ν E) S z
  · rw [bit_true hz,mul_one,process,joint,joint,mul_left_comm]
    exact mul_le_mul_of_nonneg_left (untypical_weight h _ hz) (E.law.nn _)
  rw [bit_false hz,mul_zero,mul_zero]
  exact ht.nn _

end QXY.Bose
