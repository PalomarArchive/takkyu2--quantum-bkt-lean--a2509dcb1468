module

public import QXY.Ground
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Localization with the exact support radius for both endpoints of each dual edge. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Rough

open QXY.Ray

variable {n d r b : ℕ} {c : Site n} {f g : Plane → ℝ} {E : ℝ}

structure Patch (c : Site n) (r b : ℕ) (E : ℝ) (f : Plane → ℝ) : Prop where
  pos : 0 < r
  grid : Grid r f
  periodic : Lifted n 0 f
  far : ∀ x, b ≤ dist c (project n x) → f x = 0
  cost : energy (curl n f) ≤ E
  slope : ∀ e, |curl n f e| ≤ E/16 ∨ (E = 4 ∧ |curl n f e| ≤ 1)

theorem Patch.zero (hf : Patch c r b E f) {x : Site n} (hd : b+d ≤ dist c x) :
    StillAt f x d ∧ f (pick x) = 0 := by
  have h : ∀ v, project n v = x → ∀ y, sep v y ≤ d → f y = 0 := by
    intro v hv y hy
    refine hf.far y ?_
    have hh := dist_tri c (project n y) x
    have he := dist_le (show project n y = _ from rfl) hv
    rw [sep_symm] at he
    omega
  exact ⟨fun v hv y hy => (h v hv y hy).trans (h v hv v (by rw [sep_self]; omega)).symm,
    h _ (project_pick x) _ (by rw [sep_self]; omega)⟩


theorem Patch.hides (h : Patch c r b E f) (hg : StillAt g c b) {x y : Plane}
    (he : sep x y ≤ 1) (hx : f x ≠ 0) : g x = g y := by
  have hd := lt_of_not_ge (mt (h.far x) hx)
  obtain ⟨v,hv,ha⟩ := dist_lift x c
  rw [dist_symm,sep_symm] at ha
  have := sep_tri v x y
  exact (hg v hv _ (by omega : sep v x ≤ b)).trans (hg v hv _ (by omega : sep v y ≤ b)).symm

theorem Patch.disjoint (h : Patch c r b E f) (hg : StillAt g c b) (e : Bond n) :
    curl n g e = 0 ∨ curl n f e = 0 := by
  rw [curl_at,curl_at,sub_eq_zero,sub_eq_zero]
  have he := (dual_ends e).1
  by_cases hl : f (left e) = 0
  · by_cases hr : f (right e) = 0
    · exact Or.inr (hl.trans hr.symm)
    exact Or.inl (h.hides hg (by rw [sep_symm]; exact he) hr).symm
  exact Or.inl (h.hides hg he hl)

end QXY.Rough
