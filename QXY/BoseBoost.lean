module

public import QXY.GridAccess
public import QXY.Growth
public import QXY.BurstTail
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Slower repulsion and faster hopping on a chosen family of sites, at full inverse temperature. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Bose

open QXY.Ray Matrix NormedSpace QXY.Mark

variable {m n ν : ℕ} {β : ℝ}

def relaxed (S : Finset (Site n)) (x : Site n) : ℝ := if x ∈ S then 1/2 else 1
def boost (m ν : ℕ) (S : Finset (Site n)) := field m ν (relaxed S) (speedUp 1 S)
def baseBox (m n ν : ℕ) := field m ν (standard n) (pureRate n)

theorem relaxed_bound (S : Finset (Site n)) (x : Site n) :
    1/2 ≤ relaxed S x ∧ relaxed S x ≤ 1 := by rw [relaxed]; split <;> norm_num

theorem boosted_env (S : Finset (Site n)) : Environment (relaxed S) (speedUp 1 S) :=
  ⟨fun x => (relaxed_bound S x).2,fun x => le_trans (by norm_num) (relaxed_bound S x).1,
    speedUp_nn zero_le_one S⟩

theorem boost_speed (S : Finset (Site n)) (e : Arc n) : speedUp 1 S e ≤ 4 := by
  have he := Real.exp_le_two_add_div_two_sub (by norm_num : (0:ℝ) ≤ 1) (by norm_num)
  norm_num at he
  unfold speedUp excessRate
  split <;> linarith

theorem boost_traffic (m : ℕ) (S : Finset (Site n)) (β : ℝ) :
    (traffic m (fun e => β*speedUp 1 S e)).IsSymm := by
  rw [IsSymm,traffic_t]
  simp only [speedUp,excessRate_rev]

theorem boost_confinement (h : ν ≤ m+1) (hb : 0 < β) (S : Finset (Site n)) :
    Confined m ν β (fun x => β * relaxed S x) (traffic m (fun e => β * speedUp 1 S e)) := by
  have hh := traffic_motion m (by positivity : 0 ≤ β*4)
    (fun e => mul_nonneg hb.le (speedUp_nn zero_le_one S e))
    (fun e => mul_le_mul_of_nonneg_left (boost_speed S e) hb.le)
  rw [symm_fixed (boost_traffic ..)] at hh
  refine ⟨h,hb,fun x => ?_,hh.weaken (by linarith)⟩
  linarith [mul_le_mul_of_nonneg_left (relaxed_bound S x).1 hb.le]

theorem pin_change (m ν : ℕ) (S : Finset (Site n)) (β : ℝ) :
    pinning m ν (fun x => β*relaxed S x) univ - pinning m ν (fun _ => β) univ =
      (β/2) • ∑ x ∈ S, well m ν x := by
  have he : (∑ x ∈ S, well m ν x) =
      ∑ x, if x ∈ S then well m ν x else 0 := by rw [sum_ite_mem,univ_inter]
  rw [pinning,pinning,← sum_sub_distrib,he,Finset.smul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [relaxed]
  split
  · module
  · simp

theorem boost_change (m ν : ℕ) (S : Finset (Site n)) (β : ℝ) :
    β • boost m ν S - bath m n ν β =
      (β/2) • (∑ x ∈ S, well m ν x) + β • traffic m (excessRate S) := by
  have he : traffic m (fun e => β*speedUp 1 S e) = traffic m (fun _ => β) +
      β • traffic m (excessRate S) := by
    simp only [speedUp,one_mul,mul_add,mul_one,traffic,Finset.smul_sum,smul_smul,add_smul,
      sum_add_distrib]
  rw [boost,field_scale,he,bath_eq,box,box,← pin_change]
  abel

theorem thermal_cost (hm : ν ≤ m+1) (hν : 100000001 ≤ ν) (hb : 1 ≤ β)
    (S : Finset (Site n)) :
    avg (β • boost m ν S) (β • boost m ν S - bath m n ν β) ≤
      (100000000000*(ν:ℝ)*S.card)*β := by
  have hp : 0 < β := by linarith
  have hh := boost_confinement hm hp S
  rw [boost_change,boost,field_scale,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,
    map_sum,show traffic m (excessRate S) = ∑ e, excessRate S e • jumpOp m e from rfl,map_sum]
  have h₁ := sum_le_sum (s:=S) (fun x _ => hh.pin_low hν hb x)
  rw [sum_const,nsmul_eq_mul] at h₁
  let M := box ν (fun x => β*relaxed S x) (traffic m (fun e => β*speedUp 1 S e))
  have h₂ : ∑ e, avg M (excessRate S e • jumpOp m e) ≤ 24*S.card * (16*(2*ν:ℝ)) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (excessRate_total S) (by positivity))
    rw [sum_mul]
    refine sum_le_sum fun e _ => ?_
    rw [map_smul,smul_eq_mul]
    exact mul_le_mul_of_nonneg_left ((hh.off _ _).trans
      (mul_le_mul_of_nonneg_left (scale_hi hν hb) (by norm_num))) (excessRate_nn S e)
  unfold M at h₂
  linarith only [mul_le_mul_of_nonneg_left h₁ hp.le,mul_le_mul_of_nonneg_left h₂ hp.le,
    show 0 ≤ β * (S.card:ℝ) * ν by positivity]

end QXY.Bose
