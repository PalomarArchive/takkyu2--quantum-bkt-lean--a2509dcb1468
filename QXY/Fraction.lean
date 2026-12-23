module

public import QXY.LineLaw
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Separate a positive uniform grid component, with the discarded weight localized. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Rough

open QXY.Ray

variable {E : Type} [AddCommGroup E] [Module ℝ E] {w a W : E → ℝ} {t s : E} {b c : ℝ}

def excess (d : ℕ) (w : E → ℝ) (t : E) (c : ℝ) (a : E → ℝ) (x : E) :=
  a x * (1 - c * gridMean d (bias w t x))

variable (d : ℕ) [NeZero d] (h : LineLaw w t b) (ht : Period a t) (ha : Density w a)

include h ht ha in
theorem fraction_mass :
    HasSum (fun x => w x * a x * gridMean d (bias w t x)) (gridMean d (bandMass w a t)) := by
  simpa only [grid_mul] using grid_sum d (f := fun u x => w x * a x * bias w t x u)
    (g := bandMass w a t) (fun u _ _ => (bias_sum h ht ha u).1)

include h ht ha in
theorem free_mass (c : ℝ) : HasSum (fun x => w x * freed d t c a x)
    (c * gridMean d (bandMass w a t)) := by
  have hh (u : ℝ) : HasSum (fun x => w x * a (x-u • t)) (bandMass w a t u) := by
    refine ((Equiv.subRight (u • t)).hasSum_iff.mpr
      (bias_sum h ht ha u).2.hasSum).congr_fun fun x => ?_
    change _ = w (x-u • t+u • t) * a (x-u • t)
    rw [sub_add_cancel]
  have hp := grid_sum d (f := fun u x => w x * a (x-u • t))
    (g := bandMass w a t) (fun u _ _ => hh u)
  exact (hp.mul_left c).congr_fun fun x => by rw [freed,grid_mul,mul_left_comm]

include h ht ha in
theorem excess_mass (c : ℝ) : HasSum (fun x => w x * excess d w t c a x)
    (massOf w a - c * gridMean d (bandMass w a t)) := by
  refine (ha.total.hasSum.sub ((fraction_mass d h ht ha).mul_left c)).congr_fun fun x => ?_
  rw [excess]
  ring

include h ht ha in
theorem free_density (hc : 0 ≤ c) : Density w (freed d t c a) :=
  ⟨fun _ => mul_nonneg hc (grid_nonneg d fun _ _ _ => ha.nn _), (free_mass d h ht ha _).summable⟩

include h ht ha in
theorem excess_density (hc : 0 ≤ c) (hc' : c ≤ b) : Density w (excess d w t c a) := by
  refine ⟨fun x => mul_nonneg (ha.nn x) (sub_nonneg.mpr ?_), (excess_mass d h ht ha _).summable⟩
  have hp : gridMean d (bias w t x) ≤ b⁻¹ :=
    (grid_mono d (fun u _ _ => (h.bounds x u).2)).trans_eq (grid_const ..)
  exact (mul_le_mul_of_nonneg_left hp hc).trans
    ((mul_le_mul_of_nonneg_right hc' (inv_nonneg.mpr h.rate.le)).trans_eq (mul_inv_cancel₀ h.rate.ne'))

theorem bias_eq (hm : ∀ x : E, 0 < comb w t x)
    (hr : ∀ (x : E) (v : ℝ), w (x+s+v • t)*w x = w (x+v • t)*w (x+s))
    (hw : ∀ x, 0 < w x) (x : E) : bias w t (x+s) = bias w t x := by
  have he (x : E) : comb w t (x+s)*w x = comb w t x*w (x+s) := by
    simp only [comb,← tsum_mul_right]
    exact tsum_congr fun k => by simpa only [Int.cast_smul_eq_zsmul] using hr x k
  funext u
  rw [bias,bias,div_eq_div_iff (hm _).ne' (hm _).ne',add_right_comm x s]
  apply mul_right_cancel₀ (hw x).ne'
  have hx := he x
  have hu := hr x u
  rw [add_right_comm x s] at hu
  apply mul_right_cancel₀ (hw (x+u • t)).ne'
  calc
    _ = comb w t x * (comb w t (x+u • t+s)*w (x+u • t)) * w x := by ring
    _ = comb w t x * comb w t (x+u • t) * (w (x+u • t+s)*w x) := by rw [he]; ring
    _ = _ := by rw [hu]; rw [mul_assoc (comb w t _) (comb w t (x+s)) (w x),hx]; ring

end QXY.Rough
