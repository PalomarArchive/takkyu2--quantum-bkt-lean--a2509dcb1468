module

public import QXY.Between
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Control of the weak proportion after the last curvature sample. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Pulse

open QXY.Rough Real
variable {l f g : List Node} {x y z t u p s w b : ℝ}

theorem live_of (hl : l ≠ []) (h : ∀ j ∈ l, 0 < j.2) : Live l := by
  intro x
  have he : 0 < l.length := List.length_pos_iff.mpr hl
  let j : Fin l.length := ⟨0,he⟩
  have hc : 0 < coeff (l.get j) :=
    div_pos (by exact_mod_cast h _ (List.get_mem l j)) resolution_pos
  exact sum_pos' (fun _ _ => mul_nonneg (coeff_nn _) (Real.exp_pos _).le)
    ⟨(j,true),mem_univ _,mul_pos hc (Real.exp_pos _)⟩

def Limited (l : List Node) (b : ℝ) := ∀ j, slope l j ≤ b

theorem limited_of {k : ℕ} (h : ∀ j ∈ l, radix ≤ j.1 ∧ j.1 ≤ radix*k)
    (hb : (k:ℝ) ≤ Real.exp b) : Limited l b := by
  rintro ⟨i,u⟩
  obtain ⟨h₁,h₂⟩ := h (l.get i) (List.get_mem l i)
  have ha : 1 ≤ ((l.get i).1:ℝ)/radix := (one_le_div radix_pos).mpr (by exact_mod_cast h₁)
  have hc : 0 ≤ tilt (l.get i) := Real.log_nonneg ha
  have hd : tilt (l.get i) ≤ b := by
    apply (Real.log_le_iff_le_exp (zero_lt_one.trans_le ha)).mpr
    exact le_trans ((div_le_iff₀ radix_pos).mpr (by rw [mul_comm]; exact_mod_cast h₂)) hb
  cases u <;> simp only [slope,Bool.false_eq_true,↓reduceIte] <;> linarith

theorem growth (h : Limited l b) (x : ℝ) (ht : 0 ≤ t) :
    rays l (x+t) ≤ rays l x * Real.exp (b*t) := by
  rw [rays,rays,sum_mul]
  refine sum_le_sum fun j _ => ?_
  rw [mul_add,Real.exp_add,mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (h _) ht)) (Real.exp_pos _).le) (coeff_nn _)

theorem ray_grows (hf : Live f) (hx : 0 < x) (ht : 0 ≤ t) :
    Real.log (rays f x) ≤ Real.log (rays f (x+t)) := by
  have hh := slope_line (hf x) (hf (-x))
  rw [rays_even] at hh
  have hv : 0 ≤ tiltMean f x := by nlinarith
  linarith only [slope_line (hf x) (hf (x+t)),mul_nonneg ht hv]

theorem far_share (hf : Live f) (hg : Live g) (hp : 0 < p) (h : Limited g b)
    (hx : Share f g s w p x) (hc : 0 ≤ w-s) (hd : b ≤ 2*(w-s)*x) (hz : 0 < x)
    (ht : x ≤ y) : Share f g s w p y := by
  obtain ⟨t,rfl⟩ := exists_add_of_le ht
  have hh : 0 ≤ t := by linarith
  have hv := Real.log_le_log (hg _) (growth h x hh)
  rw [Real.log_mul (hg _).ne' (Real.exp_pos _).ne',Real.log_exp] at hv
  rw [share_iff hf hg hp] at hx ⊢
  linarith only [hx,hv,ray_grows hf hz hh,mul_le_mul_of_nonneg_right hd hh,
    mul_nonneg hc (sq_nonneg t)]

end QXY.Pulse
