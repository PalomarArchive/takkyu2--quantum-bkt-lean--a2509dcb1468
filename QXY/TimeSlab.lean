module

public import QXY.BridgeMax
public import QXY.Perturb
public import QXY.TotalWind
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Pay for an amplification only during the short interval, uniformly in the entire time. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Ray

open Matrix NormedSpace

variable {I : Type} [Fintype I] [DecidableEq I] {A E : Matrix I I ℝ} {r a c : ℝ}

theorem slab_cost (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hA : A.IsSymm) (hE : E.IsSymm) (h : Bound E r) :
    (exp (a • (A+E)) * exp (c • A)).trace ≤
      Real.exp (r*a) * (exp ((a+c) • A)).trace := by
  have hh : Real.exp (-r*(a+c)) * (exp ((a+c) • (A+E))).trace ≤
      (exp ((a+c) • A)).trace := by
    rw [smul_add,neg_mul,Real.exp_neg,inv_mul_le_iff₀ (Real.exp_pos _),mul_comm r]
    exact pressure_cost (hA.smul _) (hE.smul _) (h.smul (add_nonneg ha hc))
  have hg := trace_bridge_bound (hA.add hE) hA hh ha (le_add_of_nonneg_right hc)
  rwa [add_sub_cancel_left,neg_mul,Real.exp_neg,inv_mul_le_iff₀ (Real.exp_pos _)] at hg

variable {m n : ℕ}

def excessRate (S : Finset (Site n)) (v : Arc n) :=
  if v ∈ incident S then Real.exp 1 - 1 else 0

theorem excessRate_rev (S : Finset (Site n)) (v : Arc n) :
    excessRate S (rev v) = excessRate S v := by simp [excessRate,incident,or_comm]

theorem excessRate_nn (S : Finset (Site n)) (v : Arc n) : 0 ≤ excessRate S v := by
  unfold excessRate
  split
  · linarith [Real.add_one_le_exp 1]
  exact le_rfl

theorem excessRate_total (S : Finset (Site n)) :
    ∑ v, excessRate S v ≤ 24*(S.card:ℝ) := by
  rw [show (∑ v, excessRate S v) = _ from
    sum_ite_mem univ (incident S) (fun _ => Real.exp 1-1),univ_inter,sum_const,nsmul_eq_mul]
  have hc : ((incident S).card:ℝ) ≤ 8*(S.card:ℝ) := by exact_mod_cast incident_card S
  have he := Real.exp_le_two_add_div_two_sub (by norm_num : (0:ℝ) ≤ 1) (by norm_num)
  norm_num at he
  nlinarith [Nat.cast_nonneg (α := ℝ) (incident S).card]

def speedUp (a : ℝ) (S : Finset (Site n)) (v : Arc n) := a * (1 + excessRate S v)

theorem speedUp_nn (ha : 0 ≤ a) (S : Finset (Site n)) (v : Arc n) :
    0 ≤ speedUp a S v := mul_nonneg ha (add_nonneg zero_le_one (excessRate_nn ..))

theorem slab_speed (ha : 0 ≤ a) (hc : 0 ≤ c) (S : Finset (Site n)) (m : ℕ) :
    (exp (gen m n (speedUp a S)) * evol m n c).trace ≤
      Real.exp (24 * (a*cap m^2) * S.card) * part m n (a+c) := by
  let A := kinetic m n 1
  let E := gen m n (excessRate S)
  have he : gen m n (speedUp a S) = a • (A+E) := by
    unfold A E kinetic
    rw [← gen_add,gen_scale]
    rfl
  have hh : ∀ x : ℝ, x • A = kinetic m n x := fun x => by rw [kinetic_scale,mul_one]
  have h := slab_cost ha hc (A := A) (E := E) (gen_symm _ fun _ => rfl)
    (gen_symm _ (excessRate_rev S)) (gen_bound m (excessRate_nn S))
  rw [hh c,hh (a+c),← he] at h
  refine h.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (part_pos m n _).le)
  have hg := mul_le_mul_of_nonneg_right (excessRate_total S)
    (show 0 ≤ cap m^2*a from mul_nonneg (sq_nonneg _) ha)
  linarith

end QXY.Ray
