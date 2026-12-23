module

public import QXY.Magnetometer
public import QXY.FiniteGain
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Clipping the readings reduces each hyperbolic cosine and increases the positive correction. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Polar

open Real QXY.Ray QXY.Rough
variable {m n : ℕ} {i j : Digit m} {S : Finset (Site n)} {c : ℝ}

def signal (i : Digit m) := min (gauge i) 41

def sensor (m : ℕ) : Tilt m :=
  ⟨fun i => exp (signal i/2),fun _ => (exp_pos _).le⟩

theorem sensor_sq (i : Digit m) : (sensor m).y i ^ 2 = exp (signal i) := by
  change exp (signal i/2)^2 = _
  rw [sq,← exp_add,add_halves]

theorem sensor_admissible (hm : 196 ≤ spin m) :
    (sensor m).Admissible (3/10/cap m) := by
  intro i j h
  obtain ⟨x,v,w,hv,h₁,h₂⟩ := ladder_level hm h
  let M := (signal i+signal j)/2
  let D := (signal i-signal j)/2
  have ht : M ≤ mid x v w := by
    rw [mid,h₁,h₂]
    exact div_le_div_of_nonneg_right (add_le_add (min_le_left ..) (min_le_left ..)) (by norm_num)
  have hd : cosh D ≤ cosh (diff x v w) := by
    rw [Real.cosh_le_cosh,diff,h₁,h₂,show D=(signal i-signal j)/2 from rfl,abs_div,abs_div]
    apply div_le_div_of_nonneg_right _ (abs_nonneg _)
    change |min (gauge i) 41 - min (gauge j) 41| ≤ |gauge i-gauge j|
    refine (abs_min_sub_min_le_max (gauge i) 41 (gauge j) 41).trans ?_
    rw [sub_self,abs_zero,max_eq_left (abs_nonneg _)]
  have hp := cap_pos m
  have hr := hv.nn
  have hh : (1+3/10/cap m)*cosh D*plus m i j ≤
      cap m-1/2+(3/10/cap m)*(24/25)*plus m i j*exp (-M) :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd (by positivity)) hr).trans
      (hv.single_step.trans (by
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
          (exp_le_exp.mpr (neg_le_neg ht)) (by positivity))))
  have he : (sensor m).y i * (sensor m).y j = exp M := by
    change exp (signal i/2) * exp (signal j/2) = _
    rw [← exp_add,show M = _ from add_div ..]
  have hu : exp (signal i)+exp (signal j) = 2*cosh D*exp M := by
    rw [cosh_eq,mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),add_mul,← exp_add,← exp_add]
    unfold D M
    congr 2 <;> ring
  have hs := mul_le_mul_of_nonneg_right hh (exp_pos M).le
  rw [add_mul _ _ (exp _),mul_assoc _ (exp _) (exp _),← exp_add,neg_add_cancel,exp_zero,mul_one,
    show cap m-1/2 = spin m by unfold cap; ring] at hs
  rw [sensor_sq,sensor_sq,hu,he]
  linarith only [hs]

end QXY.Polar
