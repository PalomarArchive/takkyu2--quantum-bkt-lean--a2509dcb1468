module

public import QXY.Neighbor
public import QXY.Massive

/-! Spin reflection fixes the thermal state. The equal-time planar correlator
is exactly twice the ordered public correlator, also at the same site. -/

@[expose] public section
noncomputable section

open Classical Matrix Finset NormedSpace

namespace QXY

variable {m n : ℕ}

def reverseSpin (m n : ℕ) := renameMat (K := ℝ) (reflectSpin m (Site n))

theorem reverse_raise (m : ℕ) (x : Site n) :
    reverseSpin m n (raise m x) = lower m x := by
  apply rename_ext
  intro σ τ
  have h := mirror_spin m x true σ τ
  rw [Bool.not_true,site_spin_down,site_spin_up,complexify_apply,complexify_apply,
    Complex.conj_ofReal] at h
  exact Complex.ofReal_injective h.symm

theorem reverse_lower (m : ℕ) (x : Site n) :
    reverseSpin m n (lower m x) = raise m x := by
  apply rename_ext
  intro σ τ
  have h := mirror_spin m x false σ τ
  rw [Bool.not_false,site_spin_down,site_spin_up,complexify_apply,complexify_apply,
    Complex.conj_ofReal] at h
  exact Complex.ofReal_injective h.symm

theorem reverse_evol (m n : ℕ) (c : ℝ) : reverseSpin m n (evol m n c) = evol m n c := by
  have he (a : Arc n) : reverseSpin m n (hop m a) = hop m (rev a) := by
    rw [hop,pair,map_mul,reverse_raise,reverse_lower,ladder_comm m (src_ne_dst a).symm,
      hop,pair,src_rev,dst_rev]
  rw [evol,reverseSpin,rename_exp]
  congr 1
  change reverseSpin m n (kinetic m n c) = _
  rw [kinetic_eq,map_smul,map_sum]
  simp only [he,sum_rev]

theorem pm_flip (m : ℕ) (c : ℝ) (x y : Site n) :
    (evol m n c * (lower m x * raise m y)).trace = (evol m n c * pair m x y).trace := by
  rw [← rename_trace (reflectSpin m (Site n))]
  change (reverseSpin m n _).trace = _
  rw [map_mul,map_mul,reverse_evol,reverse_lower,reverse_raise]
  rfl

theorem equal_pair (m : ℕ) (c : ℝ) (x y : Site n) :
    equalCorr m c x y * part m n c = 2 * (evol m n c * pair m x y).trace := by
  have h₁ := time_zero c 0 (raise_grade m x) (raise_grade m y) (by decide)
  have h₂ := time_zero c 0 (lower_grade m x) (lower_grade m y) (by decide)
  simp only [timeTrace,fourTrace,evol_zero,mul_one,Matrix.mul_assoc] at h₁ h₂
  rw [equal_part,sx,sx,add_mul,mul_add,mul_add,mul_add,mul_add,mul_add,
    trace_add,trace_add,trace_add,h₁,h₂,pm_flip]
  simp [pair,two_mul]

theorem G_equal (m : ℕ) (J β : ℝ) (x : Site n) :
    equalCorr m (β*J) 0 x = 2 * G m J β x := by
  apply mul_right_cancel₀ (part_pos m n (β*J)).ne'
  have he : Z m n J β = part m n (β*J) := by rw [Z,heat_eq]; rfl
  rw [equal_pair,G,he,mul_assoc,div_mul_cancel₀ _ (part_pos m n _).ne',heat_eq]
  rfl

theorem equal_cap (m : ℕ) (c : ℝ) (x : Site n) :
    equalCorr m c 0 x ≤ 2 * cap m^2 := by
  have h := mul_le_mul_of_nonneg_left (G_uniform m 1 c x) (by norm_num : (0:ℝ) ≤ 2)
  rwa [← G_equal,mul_one] at h

end QXY
