module

public import QXY.GatePolynomial
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A convex magnetometer and its chord slopes on the one-step intervals. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Polar

open Real

variable {x u v a b c w : ℝ}

def reading (x : ℝ) := 19/20*x-11/10-log (p x)

theorem log_gap (hb : 0 ≤ b) (ha : b < a) :
    2*b/a ≤ log (a+b)-log (a-b) := by
  have hp : 0 < a := hb.trans_lt ha
  rcases hb.eq_or_lt with h|h
  · subst b; simp
  let G := fun z => log (a+z)-log (a-z)
  have hd (z : ℝ) (hz : z ∈ Set.Icc 0 b) :
      HasDerivAt G ((a+z)⁻¹+(a-z)⁻¹) z := by
    have hl := hz.1
    have hu := hz.2
    simpa [G,Pi.sub_def,neg_div,one_div] using
      (((hasDerivAt_id' z).const_add a).log (show a+z ≠ 0 by linarith)).sub
        (((hasDerivAt_id' z).const_sub a).log (show a-z ≠ 0 by linarith))
  obtain ⟨z,hz,he⟩ := exists_deriv_eq_slope G h
    (fun z hz => (hd z hz).continuousAt.continuousWithinAt)
    (fun z hz => (hd z (Set.Ioo_subset_Icc_self hz)).differentiableAt.differentiableWithinAt)
  rw [(hd z (Set.Ioo_subset_Icc_self hz)).deriv,sub_zero] at he
  have hu : 2/a ≤ (a+z)⁻¹+(a-z)⁻¹ := by
    have hl : 0 < a+z := by linarith [hz.1]
    have hm : 0 < a-z := by linarith [hz.2]
    field_simp
    linarith [sq_nonneg z]
  have hh := (le_div_iff₀ h).mp (hu.trans_eq he)
  simp only [G,add_zero,sub_zero,sub_self] at hh
  rwa [div_mul_eq_mul_div] at hh

theorem p_step (hx : 0 ≤ x) (hv : 0 ≤ v) (hu : v ≤ 1/750) (hw : 0 ≤ w)
    (hs : 0 ≤ x+v-w) :
    0 ≤ (reading (x+v+w)-reading (x+v-w))/2 ∧
    (reading (x+v+w)-reading (x+v-w))/2 ≤ slope x * w := by
  have h₁ := p_ge hs
  have h₂ := p_ge (show 0 ≤ x+v+w by linarith)
  have hh : p (x+v+w)-p (x+v-w) = 2*(3/5*w) := by unfold p; ring
  have hl := log_le_sub_one_of_pos (show 0 < p (x+v+w)/p (x+v-w) by
    exact div_pos (by linarith) (by linarith))
  rw [log_div (by linarith) (by linarith)] at hl
  have hb : p (x+v+w)/p (x+v-w) ≤ 1+2*(3/5*w) := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  have hr := log_gap (show 0 ≤ 3/5*w by positivity)
    (show 3/5*w < p (x+v) by unfold p at *; linarith)
  rw [show p (x+v)+3/5*w=p (x+v+w) by unfold p; ring,
    show p (x+v)-3/5*w=p (x+v-w) by unfold p; ring] at hr
  have hr' : 2*(599/1000/p x)*w ≤ 2*(3/5*w)/p (x+v) := by
    have hy := p_ge hx
    have hz := p_ok (show 0 ≤ x+v by linarith)
    have hv' := p_ok hx
    field_simp
    have he : p (x+v) = p x + 3/5*v := by unfold p; ring
    nlinarith
  rw [reading,reading,slope]
  constructor <;> linarith

end QXY.Polar
