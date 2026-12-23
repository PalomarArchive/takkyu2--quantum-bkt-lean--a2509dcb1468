module

public import QXY.ContourCost
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Polynomial certificates for the residual of a quadrupolar trial. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Rings

open QXY.Ray

variable {m h r n : ℕ} {x y : Plane} {z a b L : ℝ} {i j : ℕ} {v : ℕ → ℝ}

def diffOp (m l c u : ℝ) :=
    coefT m * c + coefR (m-1)*(c-l) - coefR m*(u-c)

theorem coefR_nn (hm : 1 ≤ a) : 0 ≤ coefR a := by
  have hp : 0 ≤ a := by linarith
  have hn : 0 ≤ 4*a^2+4*a-3 := by nlinarith
  unfold coefR
  positivity

theorem diffOp_drop {l u e d : ℝ} (hm : 2 ≤ a) (hl : l ≤ e) (hu : u ≤ d) :
    diffOp a e b d ≤ diffOp a l b u := by
  have h₁ := mul_le_mul_of_nonneg_left hl (coefR_nn (show 1 ≤ a-1 by linarith))
  have h₂ := mul_le_mul_of_nonneg_left hu (coefR_nn (show 1 ≤ a by linarith))
  unfold diffOp
  linarith only [h₁,h₂]

theorem diffOp_inverse (hm : 2 ≤ a) :
    diffOp a (1/(a-1)^2) (1/a^2) (1/(a+1)^2) ≤ 76/45*a := by
  have hp : 0 < a := by linarith
  have hn : 0 < a-1 := by linarith
  have ht : 0 ≤ (5*a^2-6)/(15*a*(a-1)*(a+1)) :=
    div_nonneg (by nlinarith) (by positivity)
  apply le_of_sub_nonneg
  convert ht using 1
  unfold diffOp coefT coefR
  field_simp
  ring

theorem diffOp_fifth (hm : 2 ≤ a) :
    0 ≤ diffOp a (1/(a-1)^5) (1/a^5) (1/(a+1)^5) := by
  have hp : 0 < a := by linarith
  have hn : 0 < a-1 := by linarith
  have hn' : 0 < 2*a-1 := by linarith
  have hpoly : 0 ≤ 5*a^8-25*a^6+50*a^4-35*a^2+9 := by
    obtain ⟨b,hb,he⟩ := exists_nonneg_add_of_le hm
    rw [← he]
    ring_nf
    positivity
  have he : diffOp a (1/(a-1)^5) (1/a^5) (1/(a+1)^5) =
      2*(2*a-1)*(2*a+1)*(5*a^8-25*a^6+50*a^4-35*a^2+9)/(45*a^4*(a-1)^4*(a+1)^4) := by
    unfold diffOp coefT coefR
    field_simp
    ring
  rw [he]
  positivity

def dip (r h m : ℝ) := 15/38 * (1/m^2-1/h^2-r^3*(1/m^5))

theorem dip_adequate (hm : 2 ≤ a) (r h : ℝ) (hr : 0 ≤ r) :
    diffOp a (dip r h (a-1)) (dip r h a) (dip r h (a+1)) ≤ 2/3*a := by
  have hp : 0 < a := by linarith
  have h₁ := mul_nonneg (pow_nonneg hr 3) (diffOp_fifth hm)
  have h₂ : 0 ≤ coefT a * (1/h^2) := by
    have : 0 ≤ 4*a^2-1 := by nlinarith
    unfold coefT
    positivity
  have h₃ := diffOp_inverse hm
  unfold diffOp dip at *
  linarith only [h₁,h₂,h₃]

end QXY.Rings
