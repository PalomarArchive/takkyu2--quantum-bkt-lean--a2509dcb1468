module

public import QXY.CornerSquares
public import QXY.AnchorValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Take the mean over the noncorner vertices of the second square. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Rings

open QXY.Ray

variable {m h r n : ℕ} {x y u v : Plane} {z a b : ℝ}
variable {f g : Plane → ℝ} {L w : ℝ}

theorem radial_count : (radial 2).card = 12 := by rw [radial_two]; decide

def axisMean (f : Plane → ℝ) := (∑ e ∈ radial 2, f e.1)/12

theorem axisMean_le (f : Plane → ℝ) (c : ℝ) :
    variance 2 f (axisMean f) ≤ variance 2 f c := by
  have he : (∑ e ∈ radial 2, f e.1) = 12*axisMean f := by unfold axisMean; ring
  simp only [variance,sub_sq,sum_add_distrib,sum_sub_distrib,sum_const,radial_count,nsmul_eq_mul,
    ← sum_mul,← mul_sum,he]
  norm_num
  nlinarith [sq_nonneg (c-axisMean f)]

theorem axisMean_anchor (hf : Simple f) : Anchor 2 f (axisMean f) := by
  refine ⟨(ration_total (s:=radial 2) (v:=fun e => f e.1) (fun _ _ => hf _)).div ⟨12,by norm_num⟩,
    ?_,?_⟩
  · intro a b h
    have h₁ := sum_le_sum (s:=radial 2) fun e he => (h _ (in_radial.mp he).2.1.le).1
    have h₂ := sum_le_sum (s:=radial 2) fun e he => (h _ (in_radial.mp he).2.1.le).2
    rw [sum_const,radial_count,nsmul_eq_mul,Nat.cast_ofNat] at h₁ h₂
    unfold axisMean
    constructor <;> linarith
  exact (mul_le_mul_of_nonneg_left (axisMean_le f _) (sq_nonneg _)).trans (perimeter_cost (by decide) f)

theorem radial_two_le (f : Plane → ℝ) :
    variance 2 f (axisMean f) ≤ 11/4*(series (edges 1) f + series (radial 2) f) := by
  refine (axisMean_le f (focus f)).trans ?_
  have hp (x y c : ℝ) : (x-c)^2 ≤ 11/4*(x-y)^2+11/7*(y-c)^2 := by
    linarith [sq_nonneg (7*(x-y)-4*(y-c))]
  have hs := sum_le_sum (s:=radial 2) fun e _ => hp (f e.1) (f e.2) (focus f)
  rw [sum_add_distrib,← mul_sum,← mul_sum] at hs
  unfold variance series
  have he := inner_gap f
  unfold series at he
  linarith

theorem axis_energy (hf : Simple f) :
    variance 2 f (axisMean f) + series (rim 2) f ≤ 9/4 * series (edges 2) f := by
  have hp := (axisMean_anchor hf).price
  norm_num [pitch] at hp
  have hh : 0 ≤ variance 2 f (axisMean f) := sum_nonneg fun _ _ => sq_nonneg _
  rw [split_square (by decide : 0 < 2),show 2-1=1 by rfl]
  linarith only [hh,hp,radial_two_le f]

end QXY.Rings
