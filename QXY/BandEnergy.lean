module

public import QXY.FlatState
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The adjacent matrix elements of the trial state are uniformly close to the spin cap. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Ray

open Matrix

variable {m n i : ℕ} {p : Settings}

theorem inside_band (h : Large p m) (hi : i < 64) :
    99/100 ≤ amp m (bandDigit m i).val := by
  have he := band_val h hi
  have hu : m ≤ 2*(bandDigit m i).val+1 := by omega
  have hv : 2*(bandDigit m i).val ≤ m+126 := by omega
  have hh : |((bandDigit m i).val:ℝ)-cap m| ≤ 64 := by
    have h₁ : (m:ℝ) ≤ 2*(bandDigit m i).val+1 := by exact_mod_cast hu
    have h₂ : 2*((bandDigit m i).val:ℝ) ≤ m+126 := by exact_mod_cast hv
    rw [abs_le]
    constructor <;> linarith [cap_twice m]
  have hc := cap_huge h
  have hp := cap_pos m
  apply le_of_mul_le_mul_right _ hp
  apply le_of_sq_le_sq _ (mul_nonneg (amp_nn ..) hp.le)
  have hs := pow_le_pow_left₀ (abs_nonneg _) hh 2
  rw [sq_abs] at hs
  rw [amp_sq (hh.trans (by linarith))]
  nlinarith

theorem band_step (h : Large p m) (hi : i < 63) :
    99/100 * cap m ≤ plus m (bandDigit m (i+1)) (bandDigit m i) := by
  have he : (bandDigit m (i+1)).val = (bandDigit m i).val+1 := by
    rw [band_val h (by omega),band_val h (by omega),Nat.add_assoc]
  have hh := mul_le_mul_of_nonneg_left (inside_band (i := i+1) h (by omega)) (cap_pos m).le
  rw [mul_comm,cap_amp,he,Nat.cast_add,Nat.cast_one,show (m:ℝ)+2-((bandDigit m i).val+1) =
      m+1-(bandDigit m i).val by ring] at hh
  rw [plus,Matrix.of_apply,ite_eq_left he]
  exact hh

theorem band_diagonal (h : Large p m) (hi : i < 63) :
    (1/64)*(99/100 * cap m) ≤
      (flat (band m) * plus m) (bandDigit m i) (bandDigit m i) := by
  refine le_trans ?_ ((flat_bound (band_nonempty m)).1.part (plus_nn m)
    (bandDigit m i) (bandDigit m i) (bandDigit m (i+1)))
  rw [flat,Matrix.of_apply,bit_true (band_mem m (by omega)),bit_true (band_mem m (by omega)),
    band_card h,one_mul,Nat.cast_ofNat]
  exact mul_le_mul_of_nonneg_left (band_step h hi) (by norm_num)

theorem band_energy (h : Large p m) :
    97/100 * cap m ≤ (flat (band m) * plus m).trace := by
  let s := (range 63).image (bandDigit m)
  have he : s.card = 63 := (card_image_of_injOn (band_inj h 63 (by decide))).trans (card_range _)
  have hd := (flat_bound (band_nonempty m)).1.mul (plus_nn m)
  calc
    _ ≤ ∑ _ ∈ s, (1/64)*(99/100 * cap m) := by
      rw [sum_const,he,nsmul_eq_mul,Nat.cast_ofNat]
      linarith [cap_pos m]
    _ ≤ ∑ j ∈ s, (flat (band m) * plus m) j j := by
      refine sum_le_sum fun j hj => ?_
      obtain ⟨k,hk,rfl⟩ := mem_image.mp hj
      exact band_diagonal h (mem_range.mp hk)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => hd _ _

theorem reverse_energy (m : ℕ) :
    (flat (band m) * (plus m)ᵀ).trace = (flat (band m) * plus m).trace := by
  rw [← trace_transpose,transpose_mul,transpose_transpose,(flat_sym _).eq,trace_mul_comm]

end QXY.Ray
