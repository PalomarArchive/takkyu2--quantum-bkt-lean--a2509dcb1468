module

public import QXY.Curvature
public import QXY.RatioProduct
public import QXY.Mass
import Mathlib.Tactic.Linarith

/-! A massless finite-size criterion implies positive helicity on every side, including odd sides. -/

@[expose] public section
noncomputable section

open Filter Topology

namespace QXY

variable {m n : ℕ} {J β : ℝ} {i j : Bool}

theorem U_double (hc : 0 ≤ β*J) (m n : ℕ) (i : Bool) :
    doubleRatio m (β*J) n * U m (twice n) J β i ≤ U m n J β i := by
  have hl := ((curvature_U hc m (twice n) i).dilate 2).scale (doubleRatio m (β*J) n)
  have hr := (curvature_U hc m n i).scale 4
  have he := hl.compare hr (fun t => by
    simp only [angleLoss,square_box,square_free]
    exact double_loss_linear hc m n t)
  linarith

theorem even_stiffness (hJ : 0 < J) (hβ : 0 < β) (h : mass m J β i = 0)
    (k : ℕ) (j : Bool) : alpha ≤ U m (2*k) J β j := by
  rw [U_axis _ _ _ _ j i]
  exact ((mass_zero_iff hJ hβ).mp h k).trans (D_le_U hJ.le hβ.le _ _ _)

theorem stiffness (hJ : 0 < J) (hβ : 0 < β) (h : mass m J β i = 0)
    (n : ℕ) (j : Bool) : 2/25 < U m n J β j := by
  by_contra! hu
  have hc := (mul_pos hβ hJ).le
  have he := (D_le_U hJ.le hβ.le _ _ _).trans hu
  rw [square_drop] at he
  have ht : alpha ≤ U m (twice n) J β j := by
    rw [show twice n = 2*(n+2) by unfold twice; omega]
    exact even_stiffness hJ hβ h _ j
  have hs := (mul_le_mul (doubleRatio_eight hc he) ht alpha_pos.le
    (doubleRatio_pos ..).le).trans (U_double hc m n j)
  linarith [alpha_spec.1]

theorem mass_axis (m : ℕ) (J β : ℝ) (i j : Bool) : mass m J β i = mass m J β j := by
  have he : boxRate m J β i = boxRate m J β j := by
    funext k; rw [boxRate,boxRate,square_drop,square_drop]
  rw [mass,mass,he]

theorem vanishing_mass (hJ : 0 < J) (hβ : 0 < β)
    (h : Tendsto (fun n => U m n J β i) atTop (𝓝 0)) (j : Bool) :
    0 < mass m J β j := by
  obtain ⟨n,hn⟩ := (h.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 2/25))).exists
  exact (mass_nonneg hJ hβ m j).lt_of_ne (fun he =>
    (stiffness hJ hβ he.symm n i).not_ge hn.le)

end QXY
