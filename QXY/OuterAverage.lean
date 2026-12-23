module

public import QXY.LaneEnergy
public import QXY.AnchorValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The noncorner average simultaneously satisfies both trace inequalities. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Rings

open QXY.Ray

variable {m h r n : ℕ} {x y u v : Plane} {z a b : ℝ}
variable {f g : Plane → ℝ} {L w : ℝ}

def axisAvg (m : ℕ) (f : Plane → ℝ) :=
  (∑ e ∈ radial m, f e.1) / (radial m).card

def share (m : ℕ) := 7/(12*(m:ℝ))

theorem radial_positive (hm : 1 ≤ m) : (0:ℝ) < (radial m).card := by
  apply Nat.cast_pos.mpr
  apply card_pos.mpr
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  refine ⟨(((k:ℤ)+1,0),((k:ℤ),0)),in_radial.mpr ⟨.inr (.inl ⟨rfl,rfl⟩),?_⟩⟩
  simp [lev_eq]
  omega

theorem axis_le (hm : 1 ≤ m) (f : Plane → ℝ) (c : ℝ) :
    variance m f (axisAvg m f) ≤ variance m f c := by
  have hp := radial_positive hm
  have he : ∑ e ∈ radial m, f e.1 = ((radial m).card:ℝ)*axisAvg m f :=
    (mul_div_cancel₀ _ hp.ne').symm
  simp only [variance,sub_sq,sum_add_distrib,sum_sub_distrib,sum_const,nsmul_eq_mul,← sum_mul,
    ← mul_sum,he]
  linarith only [mul_nonneg hp.le (sq_nonneg (c-axisAvg m f))]

theorem axis_budget (hm : 6 ≤ m) (f : Plane → ℝ) :
    share m*variance m f (axisAvg m f) ≤ series (edges (m-1)) f + series (radial m) f := by
  obtain ⟨c,hc⟩ := trace_value hm f
  have hp : (0:ℝ)<m := Nat.cast_pos.mpr (by omega)
  refine (mul_le_mul_of_nonneg_left ((axis_le (by omega) f c).trans hc)
    (show 0 ≤ share m by unfold share; positivity)).trans_eq ?_
  unfold share
  field_simp

theorem axis_anchor (hm : 6 ≤ m) (hf : Simple f) : Anchor m f (axisAvg m f) := by
  have hp := radial_positive (by omega : 1 ≤ m)
  have : NeZero m := ⟨by omega⟩
  refine ⟨(ration_total (s:=radial m) (v:=fun e => f e.1) (fun _ _ => hf _)).div (ration_nat _),?_,?_⟩
  · intro a b h
    have h₁ := sum_le_sum (s:=radial m) fun e he => (h _ (in_radial.mp he).2.1.le).1
    have h₂ := sum_le_sum (s:=radial m) fun e he => (h _ (in_radial.mp he).2.1.le).2
    rw [sum_const,nsmul_eq_mul] at h₁ h₂
    rw [axisAvg,le_div_iff₀ hp,div_le_iff₀ hp,mul_comm a,mul_comm b]
    exact ⟨h₁,h₂⟩
  exact (mul_le_mul_of_nonneg_left (axis_le (by omega) f _) (sq_nonneg _)).trans
    (perimeter_cost (by omega) f)

end QXY.Rings
