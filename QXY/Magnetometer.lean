module

public import QXY.MeterJump
public import QXY.Polarization
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A single analytic tilt valid for all integer and half-integer spins at least 196. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Polar

open Real QXY.Ray QXY.Rough
variable {m n : ℕ} {i j : Digit m} {S : Finset (Site n)} {c : ℝ}

def gauge (i : Digit m) := reading (mz i^2/cap m)
def instrument (m : ℕ) : Tilt m :=
  ⟨fun i => exp (gauge i/2),fun i => (exp_pos (gauge i/2)).le⟩

theorem ladder_level (hm : 196 ≤ spin m) (h : i.val = j.val+1) :
    ∃ x v w, Level x v w (cap m) (plus m i j) ∧
      x+v+w=mz i^2/cap m ∧ x+v-w=mz j^2/cap m := by
  let z := (j.val:ℝ)+1-cap m
  have hp := cap_pos m
  have he : mz j = z-1/2 := by unfold z mz cap; ring
  have hi : mz i = z+1/2 := by rw [mz,h,Nat.cast_add_one]; unfold z cap; ring
  have h₁ : z^2/cap m+1/(4*cap m)+z/cap m=mz i^2/cap m := by rw [hi]; field_simp; ring
  have h₂ : z^2/cap m+1/(4*cap m)-z/cap m=mz j^2/cap m := by rw [he]; field_simp; ring
  refine ⟨z^2/cap m,1/(4*cap m),z/cap m,⟨?_,?_,?_,?_,rfl,plus_nn ..,?_⟩,h₁,h₂⟩
  · unfold cap; linarith
  · rw [h₂]; positivity
  · rw [h₁]; positivity
  · field_simp
  have hn : 0 ≤ (m:ℝ)+1-j.val :=
    sub_nonneg.mpr (by exact_mod_cast (show j.val ≤ m+1 by omega))
  rw [plus,Matrix.of_apply,ite_eq_left h,sq_sqrt (by positivity)]
  field_simp
  unfold z cap spin; ring

theorem gauge_sq (i : Digit m) : (instrument m).y i ^ 2 = exp (gauge i) := by
  change exp (gauge i/2)^2 = _
  rw [sq,← exp_add,add_halves]

theorem gauge_admissible (hm : 196 ≤ spin m) :
    (instrument m).Admissible (3/10/cap m) := by
  intro i j h
  obtain ⟨x,v,w,hv,h₁,h₂⟩ := ladder_level hm h
  have he : (instrument m).y i * (instrument m).y j = exp (mid x v w) := by
    change exp (gauge i/2) * exp (gauge j/2) = _
    rw [← exp_add,gauge,gauge,← h₁,← h₂,mid,add_div]
  have hh : exp (gauge i) + exp (gauge j) = 2*cosh (diff x v w)*exp (mid x v w) := by
    rw [cosh_eq,mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),add_mul,
      ← exp_add,← exp_add,diff,mid,gauge,gauge,← h₁,← h₂]
    congr 2 <;> ring
  have hs := mul_le_mul_of_nonneg_right hv.single_step (exp_pos (mid x v w)).le
  rw [add_mul _ _ (exp _),mul_assoc _ (exp _) (exp _),← exp_add,neg_add_cancel,exp_zero,mul_one,
    show cap m-1/2 = spin m by unfold cap; ring] at hs
  rw [gauge_sq,gauge_sq,hh,he]
  linarith only [hs]

theorem magnetometer (hm : 196 ≤ spin m) :
    ∃ r : ℝ, 1 ≤ r ∧ ∀ c ≥ r, ∀ {n : ℕ} (S : Finset (Site n)), Sparse S →
      ∑ σ, exp (∑ x ∈ S, gauge (σ x)) * evol m n c σ σ ≤ part m n c := by
  have hv := cap_pos m
  obtain ⟨r,hr,hh⟩ := Tilt.wins hm (gauge_admissible hm) (by positivity)
  refine ⟨r,hr,fun c hc n S h => ?_⟩
  simpa only [Real.exp_sum,Tilt.onSites,gauge_sq] using Tilt.second_moment (hh c hc) h

end QXY.Polar
