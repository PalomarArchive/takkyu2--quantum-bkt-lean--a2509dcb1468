module

public import QXY.Halve
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Local energy and off-diagonal one-body bounds via the largest mean occupation. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Bose

open Matrix NormedSpace

variable {n m ν : ℕ} {A : Op m n} {b t : ℝ}

def Pop (A : Op m n) (t : ℝ) : Prop :=
  ∀ x : Site n, avg A (move m x x) ≤ t

theorem Pop.nonneg (h : Pop A t) (ha : Metz A) : 0 ≤ t :=
  (avg_nn ha (move_nn m 0 0)).trans (h 0)

theorem Pop.off (h : Pop A t) (hs : A.IsSymm) (ha : Metz A) (x y : Site n) :
    avg A (move m x y) ≤ t := by
  let H := exp ((1/2:ℝ) • A)
  have hh : Hᵀ = H := by
    unfold H
    rw [← Matrix.exp_transpose,transpose_smul,hs.eq]
  have he : H*H = exp A := exp_half _
  have he' (i j : Site n) :
      (H*create m i * ((create m j)ᵀ*H)).trace = (exp A * move m i j).trace := by
    rw [← Matrix.mul_assoc,trace_mul_cycle,← Matrix.mul_assoc,
      he,move,← Matrix.mul_assoc]
  have hm := Board.schwarz (H*create m x) ((create m y)ᵀ*H)
  rw [transpose_mul,transpose_mul,hh,transpose_transpose,he',he',he'] at hm
  have k (z : Site n) := (div_le_iff₀ ha.positive).mp (show
    (exp A * move m z z).trace / (exp A).trace ≤ t from h z)
  rw [avg_apply,div_le_iff₀ ha.positive]
  linarith [k x,k y]

theorem mean_bound (ha : Metz A) (ν : ℕ) (x : Site n) (t : ℝ) :
    2*t*(avg A (move m x x)-ν)-t^2 ≤ avg A (well m ν x) := by
  have hp : PositiveEntries (well m ν x - (2*t) • move m x x + (2*t*ν+t^2) • (1:Op m n)) := by
    intro σ τ
    rw [Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,Matrix.smul_apply,well,number,
      diagonal_apply,diagonal_apply,Matrix.one_apply,smul_eq_mul,smul_eq_mul]
    split
    · nlinarith [sq_nonneg (((σ x).val:ℝ)-ν-t)]
    simp
  have hu := avg_nn ha hp
  rw [map_add,map_sub,map_smul,map_smul,avg_one ha,smul_eq_mul,smul_eq_mul] at hu
  linarith

def scale (ν : ℕ) (β : ℝ) := 100000000 + ν + 1 / Real.sqrt β

theorem scale_ge (ν : ℕ) (β : ℝ) : 100000000 + (ν:ℝ) ≤ scale ν β :=
  le_add_of_nonneg_right (by positivity)

theorem scale_pos (ν : ℕ) (β : ℝ) : 0 < scale ν β :=
  lt_of_lt_of_le (by positivity) (scale_ge ..)

theorem scale_sq (ν : ℕ) (hb : 0 < b) : 1 ≤ b * scale ν b ^ 2 := by
  have h := Real.sqrt_pos.2 hb
  calc
    1 = b * (1/Real.sqrt b)^2 := by rw [div_pow,one_pow,Real.sq_sqrt hb.le,mul_one_div,
      div_self hb.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (le_add_of_nonneg_left (by positivity)) _) hb.le

theorem scale_hi (hν : 100000001 ≤ ν) (hb : 1 ≤ b) : scale ν b ≤ 2 * ν := by
  have hu : (100000001:ℝ) ≤ ν := by exact_mod_cast hν
  have hh := Real.one_le_sqrt.mpr hb
  unfold scale
  linarith [one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 1) hh]

end QXY.Bose
