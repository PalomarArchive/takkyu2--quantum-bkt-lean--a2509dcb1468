module

public import QXY.SharpSplit
public import QXY.Remainder
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The period sum for an anisotropic Gaussian with a variable precision on each bond. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Pulse

open QXY.Ray QXY.Rough Real
variable {I : Type} [Fintype I] {d : ℕ}

def measure (δ t : I → ℝ) := ∑ i, δ i * (t i)^2
def bell (δ v x : I → ℝ) := Real.exp (-measure δ (x-v))

theorem measure_shift (δ t x v : I → ℝ) (r : ℝ) :
    measure δ (x + r • t - v) =
    measure δ (x-v) + 2*r*(∑ i, δ i * t i * (x i - v i)) + r^2 * measure δ t := by
  simp only [measure,mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun i _ => by simp only [Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul]; ring

theorem bell_shift (δ v t x : I → ℝ) (ht : 0 < measure δ t) :
    ∃ c y : ℝ, 0 < c ∧ ∀ u : ℝ,
      comb (bell δ v) t (x + u • t) = c * theta (measure δ t) (y+u) := by
  let y := (∑ i, δ i*t i*(x i-v i)) / measure δ t
  have hy : y * measure δ t = ∑ i, δ i*t i*(x i-v i) := div_mul_cancel₀ _ ht.ne'
  refine ⟨Real.exp (-(measure δ (x-v)-y^2*measure δ t)),y,Real.exp_pos _,fun u => ?_⟩
  rw [comb,theta,← tsum_mul_left]
  refine tsum_congr fun k => ?_
  rw [bell,← Int.cast_smul_eq_zsmul ℝ,add_assoc,← add_smul,measure_shift,← hy,← Real.exp_add]
  congr 1
  ring

def recoil (v : ℝ) := Real.exp (-π*(π/v))

theorem profile_law {δ t : I → ℝ} {q : ℝ} (ht : 0 < measure δ t)
    (hq : recoil (measure δ t) ≤ q) (hu : q < 1/4) (v : I → ℝ) :
    LineLaw (bell δ v) t (1-4*q) := by
  refine ⟨fun x => Real.exp_pos _,by linarith,fun x => ?_,fun x u => ?_⟩
  · obtain ⟨c,y,hc,he⟩ := bell_shift δ v t x ht
    simpa using (mul_pos hc (theta_compare ht hq (by linarith) (y+0) y).1).trans_eq (he 0).symm
  obtain ⟨c,y,hc,he⟩ := bell_shift δ v t x ht
  have hz := he 0
  rw [zero_smul,add_zero,add_zero] at hz
  rw [hz,he,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (theta_compare ht hq (by linarith) _ _).2 hc.le

def offset [NeZero d] (w : (I → ℝ) → ℝ) (t x : I → ℝ) :=
  gridMean d (fun u => comb w t (x+u • t)) - comb w t x

theorem profile_bound [NeZero d] {δ t : I → ℝ} {a q : ℝ} (ht : 0 < measure δ t)
    (hq : recoil (measure δ t) ≤ q) (hu : q < 1/4)
    (ha : 0 ≤ a) (hc : 2*(1+q^3) ≤ a*(1-3*q)) (v x : I → ℝ) :
    |offset (d := d) (bell δ v) t x| ≤ a*recoil (measure δ t)*comb (bell δ v) t x := by
  have hp : 0 ≤ recoil (measure δ t) := (Real.exp_pos _).le
  have hc' : 2*(1+recoil (measure δ t)^3) ≤ a*(1-3*recoil (measure δ t)) := by
    linarith [pow_le_pow_left₀ hp hq 3,mul_le_mul_of_nonneg_left hq ha]
  obtain ⟨c,y,hc₀,he⟩ := bell_shift δ v t x ht
  have hz := he 0
  rw [zero_smul,add_zero,add_zero] at hz
  unfold offset
  simp only [he,hz,grid_mul,← mul_sub,abs_mul,abs_of_pos hc₀]
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (grid_diff ht le_rfl (hq.trans_lt hu) ha hc' _) hc₀.le

end QXY.Pulse
