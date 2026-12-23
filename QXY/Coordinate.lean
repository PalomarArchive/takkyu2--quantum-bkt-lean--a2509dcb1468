module

public import QXY.PositiveGain
public import QXY.Geometry
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Periodic coordinates, sums over prefixes, and a logarithmic estimate. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Dipole

open QXY.Ray

variable {n d : ℕ}

theorem wrap (z : Coord n) :
    (z.val = 0 ∧ (z-1).val + 1 = side n) ∨ z.val = (z-1).val + 1 := by
  have hh := plus_one_val (z-1)
  rw [sub_add_cancel] at hh
  split at hh <;> omega

theorem prev_zero (z : Coord n) (hz : z = 0) : (z-1).val + 1 = side n := by
  have he := wrap z
  rw [← ZMod.val_eq_zero] at hz
  omega

theorem sum_initial (n d : ℕ) (hd : d ≤ side n) (g : ℕ → ℝ) :
    ∑ z : Coord n, (if z.val < d then g z.val else 0) = ∑ k ∈ range d, g k := by
  rw [← sum_filter]
  refine sum_bij (fun z _ => z.val) (fun z hz => mem_range.mpr (mem_filter.mp hz).2)
    (fun a _ b _ h => ZMod.val_injective _ h) ?_ (fun _ _ => rfl)
  intro k hk
  have ht := mem_range.mp hk
  have he : (k:Coord n).val = k := by
    rw [ZMod.val_natCast,Nat.mod_eq_of_lt (ht.trans_le hd)]
  exact ⟨k,mem_filter.mpr ⟨mem_univ _,he.symm ▸ ht⟩,he⟩

theorem prefix_sq (hd : d ≤ side n) :
    ∑ z : Coord n, (if z.val < d then ((d:ℝ)⁻¹)^2 else 0) ≤ (d:ℝ)⁻¹ := by
  rw [sum_initial n d hd (fun _ => ((d:ℝ)⁻¹)^2),sum_const,card_range,nsmul_eq_mul]
  by_cases he : d = 0
  · simp [he]
  exact le_of_eq (by field_simp)

def series (d : ℕ) := ∑ k ∈ range d, ((k:ℝ)+1)⁻¹

theorem series_le (d : ℕ) : series d ≤ 1 + Real.log (1 + (d:ℝ)) := by
  suffices h : series (d+1) ≤ 1 + Real.log (1 + (d:ℝ)) by
    rw [series,sum_range_succ] at h
    exact (le_add_of_nonneg_right (by positivity : 0 ≤ ((d:ℝ)+1)⁻¹)).trans h
  induction d with
  | zero => simp [series]
  | succ k ih =>
    have h₁ : 0 < 1+(k:ℝ) := by positivity
    have h₂ : 0 < 1+((k:ℝ)+1) := by positivity
    have h := Real.log_le_sub_one_of_pos (div_pos h₁ h₂)
    rw [Real.log_div h₁.ne' h₂.ne'] at h
    rw [series,sum_range_succ,← series,Nat.cast_add,Nat.cast_one]
    have he : (1+(k:ℝ))/(1+(k+1)) - 1 = -((k:ℝ)+1+1)⁻¹ := by field_simp; ring
    linarith

def width (d i : ℕ) := min (i+1) (d-i)

theorem width_bound (d : ℕ) (z : Coord n) : width d z.val ≤ d := by unfold width; omega

theorem width_step (hd : d < side n) (z : Coord n) :
    width d z.val ≤ width d (z-1).val + 1 ∧ width d (z-1).val ≤ width d z.val + 1 := by
  have := wrap z
  unfold width
  omega

theorem width_sum (hd : d < side n) :
    ∑ z : Coord n, (width d z.val:ℝ)⁻¹ ≤ 2 * (1 + Real.log (1 + (d:ℝ))) := by
  have he : (∑ z : Coord n, (width d z.val:ℝ)⁻¹) =
      ∑ i ∈ range d, (width d i:ℝ)⁻¹ := by
    rw [← sum_initial n d hd.le (fun i => (width d i:ℝ)⁻¹)]
    refine sum_congr rfl fun z _ => ?_
    split
    · rfl
    · next h => simp [width, Nat.sub_eq_zero_of_le (le_of_not_gt h)]
  rw [he]
  have hg : ∑ i ∈ range d, ((d-i:ℕ):ℝ)⁻¹ = series d := by
    rw [series]
    conv_rhs => rw [← sum_range_reflect]
    refine sum_congr rfl fun i hi => ?_
    rw [show d-i=d-1-i+1 by have := mem_range.mp hi; omega,Nat.cast_add,Nat.cast_one]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (series_le d) (by norm_num : (0:ℝ) ≤ 2))
  rw [two_mul,← hg]
  conv_rhs => lhs; rw [hg,series]
  rw [← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  unfold width
  rcases le_total (i+1) (d-i) with h|h
  · rw [min_eq_left h,Nat.cast_add,Nat.cast_one]
    exact le_add_of_nonneg_right (by positivity)
  rw [min_eq_right h]
  exact le_add_of_nonneg_left (by positivity)

end QXY.Dipole
