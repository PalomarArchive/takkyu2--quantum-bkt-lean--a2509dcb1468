module

public import QXY.ProfileLaw
public import QXY.FilmWin
public import QXY.PaintWind
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Uniform winding reward at every fixed realization of the unmarked background. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Mosaic

open QXY.Ray QXY.Pulse Real

variable {a b c d k l n i j r s : ℕ} {x y z t h u v q : ℝ}
open QXY.Rough QXY.Mark
variable {m : ℕ} {x : Site n} {a : Arc n} {σ τ : State m n}
variable {s r : Script n d} {B : Finset (Site n)} {U : Site n → Endpoint}

variable {P : Finset (Site n) → ℝ} {w₀ : Script n d → ℝ}
  (F : Script n d → ℝ) (D : Script n d → Site n → ℝ)

def mixed (B : Finset (Site n)) (y : Script n d × Current n) :=
  residue B y.1 * F y.1 * streamWeight B (D y.1) (fun _ => basis) y.2

theorem mixed_push (hw : ∀ r, w₀ r = gatedLaw U B r *
    (F (strip B r) * bit (Charges (D (strip B r)) (realFlow (free B r))))) :
    Push w₀ (fun s => (strip B s,free B s)) (mixed F D B) := by
  let g (y : Script n d × Current n) := F y.1 * bit (Charges (D y.1) (realFlow y.2))
  have he : mixed F D B = fun y => carried B y*g y := by
    funext y
    unfold mixed carried streamWeight netLaw g
    ring
  rw [he,show w₀ = fun r => gatedLaw U B r * g (strip B r,free B r) from funext hw]
  exact (gated_push U B d).test g

theorem basis_weight : Weight basis := by
  let X : Endpoint := ⟨26,16,le_rfl⟩
  exact (X.take_push X 0).weight (X.take_weight X 0)

theorem mixed_reward (h : Success P) (hf : ∀ r, 0 ≤ F r) (b : ℝ) (r : Script n d) :
    P B * (∑' z, mixed F D B (r,z)) ≤ 2 * ∑' z, mixed F D B (r,z) * bit (moved b (r,z)) :=
  reward_scale (mul_nonneg (residue_nn B r) (hf r)) (h B (D r)
    ((wind false (reading r):ℝ)+b) basis_weight)

theorem profile_reward (hh : Success P) (b : ℝ) (hw : Weight w₀) (hf : ∀ r, 0 ≤ F r)
    (hg : ∀ r, w₀ r = gatedLaw U B r *
      (F (strip B r) * bit (Charges (D (strip B r)) (realFlow (free B r))))) :
    P B * (∑' s, w₀ s) ≤ 2 * ∑' s, w₀ s * bit (winds b (reading s)) := by
  have h := mixed_push F D hg
  have hd := h.weight hw
  have ht := (hd.mask (moved b)).sum
  have he : (∑' s, w₀ s * bit (winds b (reading s))) =
      ∑' y, mixed F D B y * bit (moved b y) := by
    simpa only [moved_eq] using h.integrate (g := fun y => bit (moved b y))
      (hw.mask (fun s => moved b (strip B s,free B s))).sum
  rw [he,← (shift_series hw.sum.hasSum h).tsum_eq,hd.sum.tsum_prod,ht.tsum_prod,
    ← tsum_mul_left,← tsum_mul_left]
  exact (hd.sum.prod.mul_left _).tsum_le_tsum
    (fun r => mixed_reward F D hh hf b r) (ht.prod.mul_left _)

end QXY.Mosaic
