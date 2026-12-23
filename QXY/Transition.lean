module

public import QXY.BoundaryLaw
public import QXY.Endpoints
public import QXY.DyadicSpin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Both transition endpoints lie in the algebraic phase, without assuming monotonicity in β. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY

open Filter Topology

variable {J β : ℝ} {m : ℕ}

theorem massivePhase_of_pos (hJ : 0 < J) (hβ : 0 < β) {i : Bool} (h : 0 < mass m J β i) :
    massivePhase m J β i :=
  ⟨h,fun _ => massive hJ hβ,massive_vanish hJ hβ h⟩

theorem criticalPhase_of_zero (hJ : 0 < J) (hβ : 0 < β) {i : Bool} (h : mass m J β i = 0) :
    criticalPhase m J β i :=
  ⟨h,massless hJ hβ h⟩

theorem of_cold_ray (hJ : 0 < J) {b : ℝ} (h : ∀ β ≥ b, ∀ i, criticalPhase m J β i) :
    transition m J := by
  let E := {β | 0 < β ∧ 0 < mass m J β false}
  have inside : ∀ β ∈ E, ∀ i, massivePhase m J β i := by
    intro t ht i
    exact massivePhase_of_pos hJ ht.1 (by rw [mass_axis m J t i false]; exact ht.2)
  have outside : ∀ t, 0 < t → t ∉ E → ∀ i, criticalPhase m J t i := by
    intro t ht he i
    apply criticalPhase_of_zero hJ ht
    rw [mass_axis m J t i false]
    exact le_antisymm (le_of_not_gt (fun hh => he ⟨ht,hh⟩)) (mass_nonneg hJ ht ..)
  obtain ⟨a,ha,hi⟩ := high_interval m hJ
  obtain ⟨u,v,hu,hv,_,h₁,h₂,h₃,h₄⟩ := two_edges (b := b) (mass_open hJ m false) ha
    (fun t ht he => ⟨ht,mass_high hJ ht (hi t ht he) _⟩)
    (fun t ht he => he.2.ne' (h t ht false).1)
  have hp := ha.trans hu
  refine ⟨u,v,hp,hv,fun t ht hx => inside t (h₁ t ht hx),outside _ hp h₂,
    fun t ht => outside _ (hp.trans_le (hv.trans ht)) (h₃ t ht),?_⟩
  intro s hs
  obtain ⟨t,he,hx,ht⟩ := h₄ s hs
  exact ⟨t,ht.1,he,hx,inside t ht⟩

theorem fixed_transition (hm : 2^6492 ≤ spin m) (hJ : 0 < J) : transition m J := by
  obtain ⟨_,_,hc⟩ := Ray.cold_ray (Ray.concrete_large hm) hJ
  exact of_cold_ray hJ hc

end QXY
