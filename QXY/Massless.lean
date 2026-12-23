module

public import QXY.Axis
public import QXY.Power
public import QXY.Open
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Algebraic correlations, uniform positive stiffness, and absence of a condensate. -/

@[expose] public section
noncomputable section

open Classical Filter Topology

namespace QXY

variable {m n : ℕ} {J β : ℝ} {i : Bool}

theorem horizontal_floor (hc : 0 < β*J) (hu : 2/25 ≤ U m n J β false)
    (x : Coord n) {d : ℕ} (hd : rad x ≤ d) :
    axisFloor m (β*J) / (1+(d:ℝ))^4 ≤ equalCorr m (β*J) 0 (x,0) := by
  have ht := axis_lower hc hu (rad_size x)
  have he : equalCorr m (β*J) 0 (pointX n (rad x)) = equalCorr m (β*J) 0 (x,0) := by
    rcases rad_repr x with hx|hx
    · exact congrArg (fun u => equalCorr m (β*J) 0 (u,0)) hx.symm
    rw [← equal_neg _ _ (pointX n (rad x))]
    exact congrArg (equalCorr m (β*J) 0) (by simp only [pointX,Prod.neg_mk,neg_zero,← hx])
  refine le_trans ?_ (ht.trans_eq he)
  apply div_le_div_of_nonneg_left (axisFloor_pos hc _).le (by positivity)
  exact pow_le_pow_left₀ (by positivity) (add_le_add_right (by exact_mod_cast hd) _) _

theorem cartesian_floor (hc : 0 < β*J) (hu : 2/25 ≤ U m n J β false)
    (x : Site n) :
    let f := axisFloor m (β*J) / (1+(R x:ℝ))^4
    f*f / linkCost m ≤ equalCorr m (β*J) 0 x := by
  have ha := horizontal_floor hc hu x.1 (show rad x.1 ≤ R x from le_max_left ..)
  have hb := horizontal_floor hc hu x.2 (show rad x.2 ≤ R x from le_max_right ..)
  have hp := div_nonneg (axisFloor_pos hc m).le (show 0 ≤ (1+(R x:ℝ))^4 by positivity)
  refine link_equal hc.le hp hp ha ?_
  rw [equal_difference,show x - (x.1,(0:Coord n)) = (0,x.2) by ext <;> simp,equal_swap]
  exact hb

def powerFloor (m : ℕ) (c : ℝ) := axisFloor m c ^ 2 / (2*linkCost m)

theorem powerFloor_pos (hc : 0 < β*J) (m : ℕ) : 0 < powerFloor m (β*J) :=
  div_pos (pow_pos (axisFloor_pos hc m) _) (mul_pos (by norm_num) (link_pos _))

theorem power_lower_all (hc : 0 < β*J) (hu : 2/25 ≤ U m n J β false) (x : Site n) :
    powerFloor m (β*J) / (1+(R x:ℝ))^8 ≤ G m J β x := by
  have h := cartesian_floor hc hu x
  rw [G_equal] at h
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < 2 by norm_num)
  refine le_trans (le_of_eq ?_) h
  dsimp [powerFloor]
  have hl := link_pos m
  field_simp

theorem massless (hJ : 0 < J) (hβ : 0 < β) (h : mass m J β i = 0) :
    algebraic m J β i := by
  have hc := mul_pos hβ hJ
  exact ⟨powerFloor m (β*J),cap m^2,exponent m J β,powerFloor_pos hc m,pow_pos (cap_pos m) _,
    exponent_pos hJ.le hβ.le m,fun n => ⟨(stiffness hJ hβ h n i).le,fun x =>
      ⟨power_lower_all hc (stiffness hJ hβ h n false).le x,power_upper hJ.le hβ.le m x⟩⟩,
    no_condensation hJ.le hβ.le m⟩

theorem all_spin (hJ : 0 < J) (hβ : 0 < β) (m : ℕ) (i : Bool) :
    (0 < mass m J β i ∧ (∀ r, 0 < r → r < mass m J β i → exponential m J β i r) ∧
      Tendsto (fun n => U m n J β i) atTop (𝓝 0)) ∨
    (mass m J β i = 0 ∧ algebraic m J β i) := by
  rcases (mass_nonneg hJ hβ m i).eq_or_lt with h|h
  · exact Or.inr ⟨h.symm,massless hJ hβ h.symm⟩
  exact Or.inl ⟨h,fun _ => massive hJ hβ,massive_vanish hJ hβ h⟩

theorem massless_iff (hJ : 0 < J) (hβ : 0 < β) :
    mass m J β i = 0 ↔ algebraic m J β i := by
  refine ⟨massless hJ hβ,?_⟩
  rintro ⟨_,_,_,_,_,_,h,_⟩
  by_contra he
  have hm := (mass_nonneg hJ hβ m i).lt_of_ne (Ne.symm he)
  obtain ⟨n,hn⟩ := ((massive_vanish hJ hβ hm).eventually_lt_const (by norm_num : (0:ℝ) < 2/25)).exists
  exact hn.not_ge (h n).1

end QXY
