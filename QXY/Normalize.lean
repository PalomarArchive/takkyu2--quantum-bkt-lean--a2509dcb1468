module

public import QXY.BoundCone
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Scale a finite-grid plateau to unit amplitude. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Rough

open QXY.Ray

variable {n a b W k r : ℕ} {i : Scale} {H E : ℝ} {f : Plane → ℝ}

theorem normalized (s : Metric n i) (c : Site n) (hk : 0 < k)
    (hr : 0 < r) (hg : Grid r f) (hl : Lifted n 0 f) (hf : Quiet a s f)
    (ht : ∀ x, dist c (project n x) ≤ i.r-a → f x = k)
    (hb : ∀ x, b ≤ dist c (project n x) → f x = 0)
    (hs : ∀ e, |curl n f e| ≤ E*k/16)
    (he : energy (curl n f) ≤ E * (k:ℝ)^2) :
    ∃ g l, Patch c l b E g ∧ Admits (Quiet a s) g ∧ StillAt g c (i.r-a) ∧ g (pick c) = 1 := by
  let g := (k:ℝ)⁻¹ • f
  have hk' : 0 < (k:ℝ) := by exact_mod_cast hk
  have hg' : Quiet a s g := fun x y h => by simp only [g,Pi.smul_apply,hf x y h]
  have hu : ∀ x, dist c (project n x) ≤ i.r-a → g x = 1 :=
    fun x h => by simp only [g,Pi.smul_apply,smul_eq_mul,ht _ h,inv_mul_cancel₀ hk'.ne']
  refine ⟨g,r*k,⟨Nat.mul_pos hr hk,?_,?_,?_,?_,?_⟩,hg'.admitsAll,?_,hu _ (by simp)⟩
  · intro x
    obtain ⟨l,hl⟩ := hg x
    refine ⟨l,?_⟩
    have : (0:ℝ) < r := by exact_mod_cast hr
    rw [show g x = (k:ℝ)⁻¹ * f x from rfl,hl,Nat.cast_mul]
    field_simp
  · intro x v hv
    simp only [g,Pi.smul_apply,hl x v hv,Int.cast_zero,zero_mul,zero_div,add_zero]
  · intro x hx
    simp [g,hb x hx]
  · have h₀ : energy (curl n g) = energy (curl n f)/(k:ℝ)^2 := by
      simp only [g,map_smul,energy,Pi.smul_apply,smul_eq_mul,inv_mul_eq_div,div_pow,← Finset.sum_div]
    rw [h₀]
    exact (div_le_iff₀ (by positivity)).mpr he
  · intro e
    left
    rw [show g = (k:ℝ)⁻¹ • f from rfl,map_smul,Pi.smul_apply,smul_eq_mul,
      inv_mul_eq_div,abs_div,abs_of_pos hk',div_le_iff₀ hk']
    linarith only [hs e]
  intro x hx y hy
  rw [hu _ ((dist_le hx rfl).trans hy),hu _ (by rw [hx,Ray.dist_self]; omega)]

end QXY.Rough
