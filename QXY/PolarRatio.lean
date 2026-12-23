module

public import QXY.TrialEnergy
public import QXY.PolarSandwich
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Absorb the entropy of the trial state and compare partition functions at two times. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Ray

open Matrix NormedSpace

variable {m n : ℕ} {p : Settings} {c : ℝ}

def coldCut (p : Settings) (m : ℕ) :=
  max (20*Real.log ((m:ℝ)+2)) (2*p.t) / cap m^2

theorem enough_time (h : coldCut p m ≤ c) : 2*sliceTime p m ≤ c := by
  rw [sliceTime,← mul_div_assoc]
  exact (div_le_div_of_nonneg_right (le_max_right ..) (sq_nonneg _)).trans h

theorem cold_pos_time (h : coldCut p m ≤ c) : 0 < c :=
  (mul_pos (by norm_num : (0:ℝ)<2) (slice_pos p m)).trans_le (enough_time h)

theorem state_exp (m n : ℕ) :
    (Fintype.card (State m n):ℝ) = Real.exp (Real.log ((m:ℝ)+2) * vol n) := by
  rw [card_state,vol,card_site,mul_comm,Real.exp_nat_mul,Real.exp_log (by positivity)]
  push_cast
  rfl

theorem pressure_surplus (hl : Large p m) (h : coldCut p m ≤ c) (n : ℕ) :
    Real.exp (37/10 * cap m^2 * vol n * c) * (Fintype.card (State m n):ℝ) ≤
      part m n c := by
  have hp := cap_pos m
  have he : 20*Real.log ((m:ℝ)+2) ≤ c * cap m^2 :=
    (le_max_left ..).trans ((div_le_iff₀ (by positivity : 0 < cap m^2)).mp h)
  refine le_trans ?_ (pressure_floor hl (cold_pos_time h).le n)
  rw [state_exp,← Real.exp_add,Real.exp_le_exp]
  linarith [mul_le_mul_of_nonneg_right he (vol_pos n).le]

theorem part_ratio (hl : Large p m) (h : coldCut p m ≤ c) (n : ℕ) :
    Real.exp (74/10*p.t*vol n) * part m n (c - 2*sliceTime p m) ≤ part m n c := by
  have hk (x : ℝ) : x • kinetic m n 1 = kinetic m n x := by rw [kinetic_scale,mul_one]
  have hx : 0 ≤ 2*sliceTime p m := by have := slice_pos p m; positivity
  have hr : 37/10 * cap m^2 * vol n * (2*sliceTime p m) = 74/10*p.t*vol n := by
    have hp := cap_pos m
    unfold sliceTime
    field_simp
    ring
  have he : Real.exp (37/10 * cap m^2 * vol n * c) * (exp (c • (0 : Op m n))).trace ≤
      (exp (c • kinetic m n 1)).trace := by
    rw [smul_zero,exp_zero,trace_one,hk]
    exact pressure_surplus hl h n
  have ht := trace_bridge_bound Matrix.isSymm_zero
    (show (kinetic m n 1).IsSymm from gen_symm _ (fun _ => rfl)) he hx (enough_time h)
  rw [hr,smul_zero,exp_zero,one_mul,hk,hk] at ht
  exact ht

theorem all_polar (hl : Large p m) (h : coldCut p m ≤ c) (n : ℕ) :
    polarTrace m c (univ : Finset (Site n)) ≤
      quota p ^ Fintype.card (Site n) * part m n c := by
  refine (polar_slab hl n c).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (part_ratio hl h n)
    (pow_nonneg (quota_pos p).le _))
  rw [← mul_assoc,quota,← Real.exp_nat_mul,← Real.exp_add,vol]
  exact le_of_eq (by congr 2; ring)

end QXY.Ray
