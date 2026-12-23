module

public import QXY.JointGrant
public import QXY.FilmWin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Winding estimate for an isolated random set at the smaller clock error. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Weave

open QXY.Ray QXY.Rough QXY.Mark QXY.Polar QXY.Cascade QXY.Mosaic

open QXY.Ray QXY.Rough QXY.Polar

variable {n : ℕ} {Y : Type} {w : Y → ℝ} {u : Finset (Site n) → Y → ℝ}
  {C : Finset (Site n) → Y → ℝ}

def testRate : ℝ := 26/1000000

def SmallLoss (w : Y → ℝ) (u : Finset (Site n) → Y → ℝ) :=
  ∀ S, Sparse S → (∑' y, w y * u S y) ≤ testRate^S.card * ∑' y, w y

theorem paint_tame (hw : Weight w) (hc : ∀ B, Weight (C B))
    (hs : ∀ y, (∑ B, C B y) = w y) (hm : 0 < ∑ B, ∑' y, C B y)
    (hu : ∀ S y, 0 ≤ u S y) (hu' : ∀ S y, u S y ≤ 1) (hp : SmallLoss w u)
    (hd : ∀ S y, (∑ B, C B y * bit (S ⊆ B)) ≤ w y * u S y) :
    Isolated (palette C hc hm) testRate := by
  intro S hS
  rw [palette_eval,div_le_iff₀ hm,decompose_sum hc hs]
  have h₀ := (hw.test (hu S) (hu' S)).sum
  have h₂ := summable_sum (s := univ) (f := fun B y => C B y * bit (S ⊆ B))
    (fun B _ => (hc B).sum.mul_right _)
  refine (h₂.tsum_le_tsum (hd S) h₀).trans (hp S hS)

theorem paint_wind {R : Finset (Site n) → ℝ} (hR : Cluster.AdmissibleLaw testRate Mosaic.value R)
    (hw : Weight w) (hc : ∀ B, Weight (C B))
    (hs : ∀ y, (∑ B, C B y) = w y) (hm : 0 < ∑' y, w y)
    (hu : ∀ S y, 0 ≤ u S y) (hu' : ∀ S y, u S y ≤ 1) (hp : SmallLoss w u)
    (hd : ∀ S y, (∑ B, C B y * bit (S ⊆ B)) ≤ w y * u S y)
    (F : Y → Prop) (hr : ∀ B, R B * (∑' y, C B y) ≤
      2 * ∑' y, C B y * bit (F y)) :
    Mosaic.value * (∑' y, w y) ≤ 4 * ∑' y, w y * bit (F y) := by
  have he := decompose_sum hc hs
  have hpos : 0 < ∑ B, ∑' y, C B y := he.symm ▸ hm
  have ht := paint_tame hw hc hs hpos hu hu' hp hd
  have h := hR.2 _ ht
  change Mosaic.value/2 ≤ (∑ B, (∑' y, C B y)*R B) / (∑ B, ∑' y, C B y) at h
  rw [le_div_iff₀ hpos,he] at h
  have h' := sum_le_sum (s := univ) fun B _ => hr B
  have hr' := decompose_sum (g := fun B y => C B y * bit (F y))
    (w := fun y => w y * bit (F y)) (fun B => (hc B).mask F)
    (fun y => by rw [← sum_mul,hs])
  rw [← mul_sum,hr'] at h'
  simp only [mul_comm (R _)] at h'
  linarith

end QXY.Weave
