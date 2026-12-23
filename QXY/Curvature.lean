module

public import QXY.Square
public import QXY.Moments
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Comparing second derivatives of finite-volume twist losses at their common zero. -/

@[expose] public section
noncomputable section

open Filter Topology Set

namespace QXY

def Curvature (f : ℝ → ℝ) (a : ℝ) : Prop :=
  f 0 = 0 ∧ ∃ g : ℝ → ℝ, g 0 = 0 ∧ (∀ t, HasDerivAt f (g t) t) ∧ HasDerivAt g a 0

variable {f h : ℝ → ℝ} {a b : ℝ}

theorem Curvature.scale (hf : Curvature f a) (c : ℝ) :
    Curvature (fun t => c * f t) (c*a) := by
  obtain ⟨h₀,g,hg,ht,ha⟩ := hf
  exact ⟨by simp [h₀],fun t => c*g t,by simp [hg],fun t => (ht t).const_mul c,ha.const_mul c⟩

theorem Curvature.dilate (hf : Curvature f a) (c : ℝ) :
    Curvature (fun t => f (c*t)) (a*c*c) := by
  obtain ⟨h₀,g,hg,ht,ha⟩ := hf
  have hd (t : ℝ) : HasDerivAt (fun y => c*y) c t := by simpa using (hasDerivAt_id' t).const_mul c
  refine ⟨by simpa,fun t => g (c*t)*c,by simp [hg], fun t => (ht _).comp t (hd t), ?_⟩
  have e : HasDerivAt g a (c*0) := by simpa
  exact (e.comp 0 (hd 0)).mul_const c

theorem Curvature.sub (hf : Curvature f a) (hh : Curvature h b) :
    Curvature (fun t => f t - h t) (a-b) := by
  obtain ⟨h₀,g,hg,ht,ha⟩ := hf
  obtain ⟨e₀,k,hk,hr,hb⟩ := hh
  exact ⟨by simp [h₀,e₀],g-k,by simp [hg,hk],fun t => (ht t).sub (hr t),ha.sub hb⟩

theorem Curvature.nonneg (hf : Curvature f a) (h : ∀ t, 0 ≤ f t) : 0 ≤ a := by
  obtain ⟨h₀,g,hg,ht,ha⟩ := hf
  by_contra! hn
  have he : ∀ᶠ t in 𝓝[>] (0:ℝ), g t < 0 := by
    filter_upwards [ha.tendsto_slope_zero_right.eventually (gt_mem_nhds hn),
      self_mem_nhdsWithin] with t ht hpos
    simp only [zero_add,hg,sub_zero,smul_eq_mul] at ht
    exact neg_of_mul_neg_right ht (inv_nonneg.mpr (le_of_lt (show 0 < t from hpos)))
  obtain ⟨u,hu,he⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp he
  have hc : Continuous f := continuous_iff_continuousAt.mpr fun x => (ht x).continuousAt
  obtain ⟨z,hz,hg'⟩ := exists_hasDerivAt_eq_slope f g (show 0 < u from hu) hc.continuousOn
    (fun t _ => ht t)
  have hn' : g z < 0 := he hz
  rw [hg',h₀,sub_zero,sub_zero] at hn'
  exact hn'.not_ge (div_nonneg (h _) (le_of_lt hu))

theorem Curvature.compare (hf : Curvature f a) (hh : Curvature h b) (h : ∀ t, f t ≤ h t) :
    a ≤ b := sub_nonneg.mp ((hh.sub hf).nonneg fun t => sub_nonneg.mpr (h t))

def angleLoss (m n : ℕ) (J β : ℝ) (i : Bool) (θ : ℝ) :=
  1 - twistedZ m n J β i θ / Z m n J β

theorem curvature_U {J β : ℝ} (hc : 0 ≤ β*J) (m n : ℕ) (i : Bool) :
    Curvature (angleLoss m n J β i) (U m n J β i) := by
  have hz := twistedZ_pos m n J β i 0
  rw [zero_angle] at hz
  have h₁ : deriv (fun θ => Real.log (twistedZ m n J β i θ)) =
      speed m n (β * J) i / twistedZ m n J β i :=
    funext fun θ => ((deriv_Z hc m n i θ).log (twistedZ_pos ..).ne').deriv
  have h₂ := ((deriv_speed hc m n i).div (deriv_Z hc m n i 0)
    (twistedZ_pos ..).ne').deriv
  rw [zero_angle, speed_zero, mul_zero, sub_zero] at h₂
  refine ⟨by rw [angleLoss,zero_angle,div_self hz.ne',sub_self],
    fun θ => -(speed m n (β*J) i θ / Z m n J β), by simp [speed_zero],
    fun t => ((deriv_Z hc m n i t).div_const _).const_sub 1, ?_⟩
  rw [U,h₁,h₂,show (∑' l, acceleration m n (β*J) i l 0) * Z m n J β / Z m n J β ^ 2 =
      (∑' l, acceleration m n (β*J) i l 0) / Z m n J β by field_simp]
  exact ((deriv_speed hc m n i).div_const _).neg

end QXY
