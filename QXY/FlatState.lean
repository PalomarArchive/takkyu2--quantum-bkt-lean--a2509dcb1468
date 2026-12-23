module

public import QXY.Barrier
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A normalized equal-amplitude state on a band of 64 consecutive spin digits. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Ray

open Matrix

variable {D : Type} [Fintype D]

def flat (S : Finset D) : Mat D ℝ := Matrix.of fun i j =>
  bit (i ∈ S) * bit (j ∈ S) / S.card

omit [Fintype D] in
theorem flat_sym (S : Finset D) : (flat S).IsSymm := by
  ext i j
  simp [flat,mul_comm]

theorem bit_sum (S : Finset D) : (∑ i, bit (i ∈ S)) = (S.card:ℝ) := by
  rw [← sum_subset (subset_univ S) (fun i _ h => bit_false h)]
  rw [sum_congr rfl (g := fun _ => (1:ℝ)) (fun i h => bit_true h),sum_const,nsmul_eq_mul,mul_one]

theorem bit_sq (P : Prop) : bit P * bit P = bit P := by by_cases h : P <;> simp [bit,h]

variable {S : Finset D}

theorem flat_idem (hs : S.Nonempty) : flat S * flat S = flat S := by
  have hp : (S.card:ℝ) ≠ 0 := by exact_mod_cast (card_pos.mpr hs).ne'
  ext i j
  rw [Matrix.mul_apply]
  calc
    _ = ∑ k, (bit (i ∈ S) * bit (j ∈ S) / S.card^2) * bit (k ∈ S) := by
      exact sum_congr rfl fun k _ => by
        simp only [flat,Matrix.of_apply]
        have he := bit_sq (k ∈ S)
        field_simp
        rw [sq,he]
    _ = _ := by rw [← mul_sum,bit_sum,flat,Matrix.of_apply]; field_simp

theorem flat_trace (hs : S.Nonempty) : (flat S).trace = 1 := by
  have hp : (S.card:ℝ) ≠ 0 := by exact_mod_cast (card_pos.mpr hs).ne'
  simp only [trace,diag_apply,flat,Matrix.of_apply,bit_sq,← sum_div,bit_sum,div_self hp]

theorem flat_bound (hs : S.Nonempty) : Bound (flat S) 1 := by
  have hp : (S.card:ℝ) ≠ 0 := by exact_mod_cast (card_pos.mpr hs).ne'
  have hr (i : D) : (∑ j, flat S i j) ≤ 1 := by
    simp only [flat,Matrix.of_apply,← sum_div,← mul_sum,bit_sum,mul_div_cancel_right₀ _ hp]
    exact bit_le _
  refine ⟨fun i j => div_nonneg (mul_nonneg (bit_nn _) (bit_nn _)) (Nat.cast_nonneg _),hr,
    fun i => ?_⟩
  change (∑ j, (flat S)ᵀ i j) ≤ 1
  rw [(flat_sym S).eq]
  exact hr i

variable {m : ℕ} {p : Settings}

def bandDigit (m i : ℕ) : Digit m :=
  if h : m/2+i < m+2 then ⟨m/2+i,h⟩ else 0

def band (m : ℕ) := (range 64).image (bandDigit m)

theorem m_lower (h : Large p m) : 2046 ≤ m := by
  have hc := cap_huge h
  rw [show cap m = ((m:ℝ)+2)/2 from by unfold cap spin; ring] at hc
  exact_mod_cast (show 2046 ≤ (m:ℝ) by linarith)

theorem band_val (h : Large p m) {i : ℕ} (hi : i < 64) :
    (bandDigit m i).val = m/2+i := by
  have ht := m_lower h
  simp [bandDigit,show m/2+i < m+2 by omega]

theorem band_inj (h : Large p m) (k : ℕ) (hk : k ≤ 64) :
    Set.InjOn (bandDigit m) (range k : Finset ℕ) := by
  intro i hi j hj he
  have hg := congrArg Fin.val he
  rw [band_val h ((mem_range.mp hi).trans_le hk),band_val h ((mem_range.mp hj).trans_le hk)] at hg
  omega

theorem band_card (h : Large p m) : (band m).card = 64 := by
  rw [band,card_image_of_injOn (band_inj h 64 le_rfl),card_range]

theorem band_nonempty (m : ℕ) : (band m).Nonempty :=
  ⟨_,mem_image.mpr ⟨0,mem_range.mpr (by decide),rfl⟩⟩

theorem band_mem (m : ℕ) {i : ℕ} (hi : i < 64) : bandDigit m i ∈ band m :=
  mem_image.mpr ⟨i,mem_range.mpr hi,rfl⟩

end QXY.Ray
