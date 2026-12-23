module

public import QXY.Theta
public import QXY.LineLaw
public import QXY.Soft
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Square completion at arbitrary real centers and the summation law for a current shift. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Rough

open QXY.Ray Real

variable {I : Type} [Fintype I]

def gaussian (δ : ℝ) (v x : I → ℝ) := Real.exp (-δ * energy (x-v))

theorem line_square (t x v : I → ℝ) (r : ℝ) :
    energy (x + r • t - v) =
    energy (x-v) + 2*r*(∑ i, t i * (x i - v i)) + r^2 * energy t := by
  simp only [energy,mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun i _ => by simp only [Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul]; ring

theorem shifted_line (δ : ℝ) (v t x : I → ℝ) (ht : 0 < energy t) :
    ∃ c y : ℝ, 0 < c ∧ ∀ u : ℝ,
      comb (gaussian δ v) t (x + u • t) = c * theta (δ * energy t) (u+y) := by
  let y := (∑ i, t i*(x i-v i)) / energy t
  have hy : y * energy t = ∑ i, t i*(x i-v i) := div_mul_cancel₀ _ ht.ne'
  refine ⟨Real.exp (-δ*(energy (x-v)-y^2*energy t)),y,Real.exp_pos _,fun u => ?_⟩
  rw [comb,theta,← tsum_mul_left]
  refine tsum_congr fun k => ?_
  rw [gaussian,← Int.cast_smul_eq_zsmul ℝ,add_assoc,← add_smul,line_square,← hy,← Real.exp_add]
  congr 1
  ring

theorem normal_law {δ q : ℝ} {t : I → ℝ} (hd : 0 < δ) (ht : 0 < energy t)
    (hq : Real.exp (-π*(π/(δ*energy t))) ≤ q) (hu : 4*q < 1) (v : I → ℝ) :
    LineLaw (gaussian δ v) t (1-4*q) := by
  refine ⟨fun x => Real.exp_pos _,sub_pos.mpr hu,fun x => ?_,fun x u => ?_⟩
  · obtain ⟨c,y,hc,he⟩ := shifted_line δ v t x ht
    simpa using (mul_pos hc (theta_compare (mul_pos hd ht) hq hu (0+y) y).1).trans_eq (he 0).symm
  obtain ⟨c,y,hc,he⟩ := shifted_line δ v t x ht
  have hz := he 0
  rw [zero_smul,add_zero,zero_add] at hz
  rw [hz,he,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (theta_compare (mul_pos hd ht) hq hu _ _).2 hc.le

end QXY.Rough
