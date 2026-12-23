module

public import QXY.TwoTails
public import QXY.Survival
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Turn an unnormalized decomposition with rare defects into a winding probability. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Ray

variable {X Y : Type} [Fintype X] {w : Y → ℝ} {g : X → Y → ℝ}

theorem decompose_sum (hg : ∀ i, Weight (g i)) (hs : ∀ y, (∑ i, g i y) = w y) :
    (∑ i, ∑' y, g i y) = ∑' y, w y := by
  rw [← Summable.tsum_finsetSum (f := g) (fun i _ => (hg i).sum)]
  exact tsum_congr hs

def palette (g : X → Y → ℝ) (hg : ∀ i, Weight (g i))
    (hp : 0 < ∑ i, ∑' y, g i y) : Mean X where
  apply f := (∑ i, (∑' y, g i y)*f i) / (∑ i, ∑' y, g i y)
  const a := by rw [← sum_mul,mul_div_cancel_left₀ _ hp.ne']
  add _ _ := by simp only [mul_add,sum_add_distrib,add_div]
  scale a _ := by simp only [mul_left_comm _ a,← mul_sum,mul_div_assoc]
  mono h := div_le_div_of_nonneg_right (sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_left (h i) (tsum_nonneg (hg i).nn)) hp.le

theorem palette_eval (hg : ∀ i, Weight (g i)) (hp : 0 < ∑ i, ∑' y, g i y)
    (a : X → ℝ) : palette g hg hp a =
      (∑' y, ∑ i, g i y * a i) / (∑ i, ∑' y, g i y) := by
  rw [Summable.tsum_finsetSum (f := fun i y => g i y * a i)
    (fun i _ => (hg i).sum.mul_right _)]
  simp only [tsum_mul_right]
  rfl

variable {n k : ℕ} {P Q : Site n → Y → Prop} {C : Finset (Site n) → Y → ℝ}

theorem palette_tame (hw : Weight w) (hc : ∀ B, Weight (C B))
    (hs : ∀ y, (∑ B, C B y) = w y) (hm : 0 < ∑ B, ∑' y, C B y)
    (hp : Light w P) (hq : Light w Q)
    (hd : ∀ S y, (∑ B, C B y * bit (S ⊆ B)) ≤ w y * shock P Q S y) :
    Tame (palette C hc hm) rare := by
  intro S
  rw [palette_eval,div_le_iff₀ hm,decompose_sum hc hs]
  refine le_trans ?_ (light_bound hw hp hq S)
  refine Summable.tsum_le_tsum (hd S) ?_ (hw.test (shock_nn P Q S) (shock_le P Q S)).sum
  exact summable_sum (f := fun B y => C B y * bit (S ⊆ B))
    (fun B _ => (hc B).sum.mul_right _)

theorem colors_wind {P Q : Site (sample k) → Y → Prop}
    {C : Finset (Site (sample k)) → Y → ℝ}
    (hw : Weight w) (hc : ∀ B, Weight (C B))
    (hs : ∀ y, (∑ B, C B y) = w y) (hm : 0 < ∑' y, w y)
    (hp : Light w P) (hq : Light w Q)
    (hd : ∀ S y, (∑ B, C B y * bit (S ⊆ B)) ≤ w y * shock P Q S y)
    (R : Y → Prop) (hr : ∀ B, success k B * (∑' y, C B y) ≤
      2 * ∑' y, C B y * bit (R y)) :
    (∑' y, w y) ≤ 4 * ∑' y, w y * bit (R y) := by
  have he := decompose_sum hc hs
  have hpos : 0 < ∑ B, ∑' y, C B y := he.symm ▸ hm
  have h := succeeds _ (palette_tame hw hc hs hpos hp hq hd)
  change 1/2 ≤ (∑ B, (∑' y, C B y)*success k B) / (∑ B, ∑' y, C B y) at h
  rw [le_div_iff₀ hpos,he] at h
  have h' := sum_le_sum (s := univ) fun B _ => hr B
  have hr' := decompose_sum (g := fun B y => C B y * bit (R y))
    (w := fun y => w y * bit (R y)) (fun B => (hc B).mask R)
    (fun y => by rw [← sum_mul,hs])
  rw [← mul_sum,hr'] at h'
  simp only [mul_comm (success k _)] at h'
  linarith

end QXY.Ray
