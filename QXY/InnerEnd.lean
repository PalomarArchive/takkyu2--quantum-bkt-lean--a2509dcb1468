module

public import QXY.InnerPace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Estimate the residual loss at the transition to the outer half. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Rings

open QXY.Ray

variable {m h r n : ℕ} {x y u v : Plane} {z a b : ℝ}
variable {f g : Plane → ℝ} {L w : ℝ}
variable {y' u' : ℝ}

def edgeScale (a : ℝ) := (306*a-55)/(500*a)

theorem edge_lower_bound (ha : 5 ≤ a) : 59/100 ≤ edgeScale a := by
  rw [edgeScale,le_div_iff₀ (by linarith)]
  linarith

theorem scale_sq (ha : 5 ≤ a) : edgeScale a ^ 2 ≤ 9/8*a/(3*a+1) := by
  have hp : 0 < a := by linarith
  unfold edgeScale
  field_simp
  apply sub_nonneg.mp
  obtain ⟨b,hb,rfl⟩ := exists_nonneg_add_of_le ha
  ring_nf
  positivity

theorem scale_price (ha : 5 ≤ a) :
    reserve (edgeScale a)*(4*a+1)^3 ≤ 465/1000 * (2*a+1)^3 := by
  have hp : 0 < a := by linarith
  have he : (1-edgeScale a)/(1+edgeScale a) = (194*a+55)/(806*a-55) := by
    unfold edgeScale
    have hh : 0 < 806*a-55 := by linarith
    have hk : 0 < 1+(306*a-55)/(500*a) := by
      change 0 < 1+edgeScale a
      linarith [edge_lower_bound ha]
    field_simp
    ring
  have hh : 0 < 806*a-55 := by linarith
  rw [reserve,he,div_pow,div_mul_eq_mul_div,div_le_iff₀ (pow_pos hh 2)]
  apply sub_nonneg.mp
  obtain ⟨b,hb,rfl⟩ := exists_nonneg_add_of_le ha
  ring_nf
  positivity

theorem inner_end (hr : 5 ≤ r) (hz : 0 ≤ z) (hs : z^2 < 2/5)
    (ha : innerScale r (2*r) ≤ z^2) :
    7/5 ≤ z*(z+2) ∧ reserve z*(2*↑(2*r:ℕ)+1:ℝ)^3 ≤ 465/1000*(2*r+1:ℝ)^3 := by
  have ht : (5:ℝ) ≤ r := by exact_mod_cast hr
  have he : edgeScale r ≤ z := by
    have hi : innerScale r (2*r) = 9/8*r/(3*r+1:ℝ) := by
      unfold innerScale
      push_cast
      ring_nf
    rw [hi] at ha
    nlinarith [scale_sq ht,edge_lower_bound ht]
  constructor
  · nlinarith [edge_lower_bound ht]
  have hp : 0 < 1+edgeScale r := by linarith [edge_lower_bound ht]
  have hb : reserve z ≤ reserve (edgeScale r) := by
    apply pow_le_pow_left₀
    · exact div_nonneg (by nlinarith) (by positivity)
    rw [div_le_div_iff₀ (by positivity) hp]
    linarith
  push_cast
  rw [show (2:ℝ)*(2*r)=4*r by ring]
  exact (mul_le_mul_of_nonneg_right hb (by positivity)).trans (scale_price ht)

end QXY.Rings
