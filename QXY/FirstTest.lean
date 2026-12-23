module

public import QXY.Sides
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Exact support count for a linear ramp around a square of radius one. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Rough

open QXY.Ray

variable {n W : ℕ} {c : Site n} {i : Scale}

def flatcap (c : Site n) (W : ℕ) (x : Plane) : ℝ :=
  (tipHat 1 W (dist c (project n x)) : ℝ)

theorem flatcap_edge (u : Bool) (x : Site n) (h : curl n (flatcap c W) (x,u) ≠ 0) :
    x ∈ sides u c W := by
  let p := pick x
  have he : flatcap c W p ≠ flatcap c W (p-dir u) := by
    intro he
    apply h
    cases u
    · exact sub_eq_zero.mpr he
    exact sub_eq_zero.mpr he.symm
  let t := dist c (project n p)
  let r := dist c (project n (p-dir u))
  have hv : tipHat 1 W t ≠ tipHat 1 W r := fun h => he (congrArg Nat.cast h)
  have ht : t ≤ r+1 ∧ r ≤ t+1 := by
    exact ⟨close_proj c _ _ (by cases u <;> simp [sep,dir,unitV,unitH]),
      close_proj c _ _ (by cases u <;> simp [sep,dir,unitV,unitH])⟩
  obtain ⟨j,hj,hk⟩ : ∃ j < W, (t = j+1 ∧ t < r) ∨ (r = j+1 ∧ r < t) := by
    unfold tipHat at hv
    refine ⟨min t r - 1,by omega,by omega⟩
  refine mem_biUnion.mpr ⟨j,mem_range.mpr hj,mem_union.mpr ?_⟩
  have hp : project n p = x := project_pick _
  rcases hk with ⟨ha,hb⟩|⟨ha,hb⟩
  · obtain ⟨v,hv,hs⟩ := dist_lift p c
    rw [Ray.dist_symm] at hs
    exact Or.inl (hp ▸ far_lift u hv (hs.trans ha) (ha ▸ hb))
  obtain ⟨v,hv,hs⟩ := dist_lift (p-dir u) c
  rw [Ray.dist_symm] at hs
  exact Or.inr (hp ▸ near_lift u hv (hs.trans ha) (ha ▸ hb))

theorem flatcap_lip (c : Site n) (W : ℕ) (e : Bond n) :
    |curl n (flatcap c W) e| ≤ 1 := by
  have hd := (dual_ends e).1
  rw [curl_at,flatcap,flatcap]
  exact_mod_cast (show |(tipHat 1 W (dist c (project n (left e))):ℤ) -
      tipHat 1 W (dist c (project n (right e)))| ≤ 1 by
    have h₁ := close_proj c _ _ hd
    have h₂ := close_proj c _ _ (show sep (right e) (left e) ≤ 1 by rw [sep_symm]; exact hd)
    unfold tipHat
    rw [abs_le]
    omega)

theorem flatcap_energy (c : Site n) (W : ℕ) :
    energy (curl n (flatcap c W)) ≤ 4*(W:ℝ)^2 + 8*W := by
  have h (u : Bool) : ∑ x : Site n, (curl n (flatcap c W) (x,u))^2 ≤ 2*(W:ℝ)^2+4*W := by
    refine (energy_cost (fun x => curl n (flatcap c W) (x,u))
      (flatcap_edge u) (fun _ => flatcap_lip _ _ _)).trans ?_
    rw [one_pow,mul_one]
    exact_mod_cast sides_card u c W
  rw [energy,Fintype.sum_prod_type_right,Fintype.sum_bool]
  linarith [h true,h false]

theorem flatcap_test (hi : i.r = 2) (hb : i.B = 0) (hw : 2 ≤ W) (w : Layer)
    (hr : w.r = 1) (hd : W+1 ≤ w.b) (he : 4*(W:ℝ)^2 + 8*W ≤ w.E*(W:ℝ)^2)
    (s : Metric n i) : Tests w n (Quiet 1 s) := by
  intro c
  have hq : Level s (flatcap c W) := by
    intro x y h _
    have h' := s.bound h
    rw [hb,Nat.cast_zero,mul_zero,zero_add] at h'
    rw [sep_zero (show sep x y = 0 by apply Nat.eq_zero_of_le_zero; exact_mod_cast h')]
  rw [show w.r = i.r-1 by omega]
  have hs (e : Bond n) : |curl n (flatcap c W) e| ≤ w.E*W/16 := by
    refine (flatcap_lip ..).trans ?_
    have hp : (2:ℝ) ≤ W := by exact_mod_cast hw
    apply le_of_mul_le_mul_right _ (show (0:ℝ) < W by linarith)
    nlinarith
  refine normalized s c (show 0 < W by omega) (by decide : 0 < 1) ?_ ?_ hq.quiet ?_ ?_ hs
    ((flatcap_energy c W).trans he)
  · intro x
    exact ⟨(tipHat 1 W (dist c (project n x)) : ℤ),by simp [flatcap]⟩
  · intro x v hv
    simp [flatcap,hv]
  · intro x hx
    unfold flatcap
    have hh : tipHat 1 W (dist c (project n x)) = W := by unfold tipHat; omega
    rw [hh]
  intro x hx
  unfold flatcap
  have hh : tipHat 1 W (dist c (project n x)) = 0 := by unfold tipHat; omega
  rw [hh,Nat.cast_zero]

end QXY.Rough
