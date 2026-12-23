module

public import QXY.PeakLoss
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A local test yields a simultaneous second-moment estimate at all independent sets. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Polar

open QXY.Ray QXY.Rough Matrix NormedSpace
variable {m n : ℕ} {σ τ : State m n} {i j : Digit m} {x : Site n} {a : Arc n} {S V : Finset (Site n)}
  {c : ℝ} {A : Op m n}

namespace Tilt

variable {t : Tilt m} {δ : ℝ}

def Works (t : Tilt m) (c : ℝ) :=
  ∀ {n : ℕ} (S : Finset (Site n)), Sparse S →
    t.mass S c ≤ (exp (c • kinetic m n 1)).trace

theorem fee_test {R U T : ℝ} (r : Rates m) (ht : t.Admissible δ) (hd : 0 < δ)
    (hR : Bound t.active.gain R) (hr : 1 ≤ R)
    (hU : Bound t.stay.gain U) (hu : 1 ≤ U)
    (hw : 1 ≤ T) (hT : Bound (pin m).gain T) (hc' : 0 < c)
    (hx : R ≤ Real.exp (c*(δ*r.share*cap m^2)))
    (hy : U*T^5 ≤ Real.exp (c*(1/100*cap m^2))) : t.Works c := by
  intro n S h
  obtain ⟨W,hW,hmx⟩ := exists_max_image S.powerset (fun W => t.mass W c) (powerset_nonempty _)
  have hsub := mem_powerset.mp hW
  have hh : t.Peak W c := fun V hv => hmx _ (mem_powerset.mpr (hv.trans hsub))
  have hs : Sparse W := fun a ha hb => h a (hsub ha) (hsub hb)
  have he : W = ∅ := by
    by_contra hn
    exact no_peak r ht hd hs (nonempty_iff_ne_empty.mpr hn) hc'.le hh
      (peak_active r hR hr hc' hh hx) (peak_stay hU hu hw hT r hc' hs hh hy)
  exact (hmx _ (mem_powerset.mpr (Subset.refl S))).trans_eq (he ▸ mass_empty t n c)

theorem wins (hm : 196 ≤ spin m) (ht : t.Admissible δ) (hd : 0 < δ) :
    ∃ r : ℝ, 1 ≤ r ∧ ∀ c ≥ r, t.Works c := by
  obtain ⟨R,hr,hR⟩ := t.active.gain_bound
  obtain ⟨U,hu,hU⟩ := t.stay.gain_bound
  obtain ⟨T,hw,hT⟩ := (pin m).gain_bound
  have hp := cap_pos m
  let r := basicRates hm
  have hs := r.pos
  refine ⟨max 1 (max (R/(δ*r.share*cap m^2)) ((U*T^5)/(1/100*cap m^2))),le_max_left ..,?_⟩
  intro c hc
  obtain ⟨h₁,h₂,h₃⟩ := (show 1 ≤ c ∧ R/(δ*r.share*cap m^2) ≤ c ∧ (U*T^5)/(1/100*cap m^2) ≤ c from
    by simpa only [max_le_iff] using hc)
  have hc' : 0 < c := by linarith
  have hx : R ≤ Real.exp (c*(δ*r.share*cap m^2)) := by
    linarith [(div_le_iff₀ (by positivity)).mp h₂,Real.add_one_le_exp (c*(δ*r.share*cap m^2))]
  have hy : U*T^5 ≤ Real.exp (c*(1/100*cap m^2)) := by
    linarith [(div_le_iff₀ (by positivity)).mp h₃,Real.add_one_le_exp (c*(1/100*cap m^2))]
  intro n S h
  exact fee_test r ht hd hR hr hU hu hw hT hc' hx hy S h

def onSites (t : Tilt m) (S : Finset (Site n)) (σ : State m n) := ∏ x ∈ S, t.y (σ x)^2

theorem gate_cell (t : Tilt m) (S : Finset (Site n)) :
    (t.gates S).input = diagonal (t.onSites S) := by
  ext σ τ
  rw [gates,Mixer.exhibit_input,active_input,tensor,Matrix.of_apply,diagonal_apply]
  by_cases he : σ = τ
  · subst τ
    rw [ite_eq_left rfl,← prod_subset (subset_univ S) (fun x _ hx => by
      rw [ite_eq_right hx,Matrix.one_apply_eq])]
    exact prod_congr rfl fun x hx => by rw [ite_eq_left hx,diagonal_apply_eq]
  obtain ⟨x,hx⟩ := Function.ne_iff.mp he
  rw [ite_eq_right he]
  exact prod_eq_zero (mem_univ x) (by by_cases h : x ∈ S <;>
    simp [h,diagonal_apply_ne _ hx,Matrix.one_apply_ne hx])

theorem second_moment (w : t.Works c) (h : Sparse S) :
    ∑ σ, t.onSites S σ * evol m n c σ σ ≤ part m n c := by
  have he := w S h
  rw [mass,Mixer.weight,gate_cell,kinetic_scale,mul_one,trace] at he
  simpa only [diag_apply,mul_diagonal,mul_comm,part,evol] using he

end Tilt

end QXY.Polar
