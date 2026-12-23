module

public import QXY.SPowers
import Mathlib.Tactic.Linarith

/-! A trace-ratio estimate uniform in the matrix dimension. Absolute values
handle odd powers, including a possibly negative leading eigenvalue. -/

@[expose] public section
noncomputable section

open Classical Matrix Finset

namespace QXY

variable {D : Type} [Fintype D] {N L : ℕ} {x : D → ℝ} {b : ℝ}

theorem power_max (hn : Even N) (hp : N ≠ 0) (hs : ∑ i, x i ^ N ≤ 1) (i : D) :
    |x i| ≤ 1 := by
  apply le_of_pow_le_pow_left₀ hp zero_le_one
  rw [hn.pow_abs, one_pow]
  exact (single_le_sum (f := fun j => x j ^ N) (fun j _ => hn.pow_nonneg _) (mem_univ i)).trans hs

theorem powers_shrink (hn : Even N) (hp : N ≠ 0) (hs : ∑ i, x i ^ N ≤ 1) (hl : N ≤ L) :
    ∑ i, |x i| ^ L ≤ 1 := by
  refine le_trans (sum_le_sum fun i _ => ?_) hs
  rw [← hn.pow_abs]
  exact pow_le_pow_of_le_one (abs_nonneg _) (power_max hn hp hs i) hl

theorem sum_lower (y : D → ℝ) (i : D) :
    2 * |y i| - ∑ j, |y j| ≤ |∑ j, y j| := by
  rw [← add_sum_erase univ (fun j => |y j|) (mem_univ i), ← add_sum_erase univ y (mem_univ i)]
  have h := abs_sub_abs_le_abs_sub (y i) (-(∑ j ∈ univ.erase i, y j))
  rw [abs_neg,sub_neg_eq_add] at h
  linarith only [h, abs_sum_le_sum_abs y (univ.erase i)]

theorem power_lower [Nonempty D] (hn : Even N) (hp : N ≠ 0) (hs : ∑ i, x i ^ N ≤ 1)
    (hl : N ≤ L) (hl' : L ≤ 8 * N) :
    16 * (∑ i, x i ^ (2*N)) - 15 ≤ |∑ i, x i ^ L| := by
  obtain ⟨i,_,hi⟩ := univ.exists_max_image (fun j => x j ^ N) univ_nonempty
  have hf : (∑ j, x j ^ (2*N)) ≤ x i ^ N := by
    refine le_trans ?_ (mul_le_of_le_one_left (hn.pow_nonneg (x i)) hs)
    rw [sum_mul]
    refine sum_le_sum fun j hj => ?_
    rw [two_mul N,pow_add]
    exact mul_le_mul_of_nonneg_left (hi j hj) (hn.pow_nonneg _)
  have h₁ := pow_le_pow_of_le_one (abs_nonneg _) (power_max hn hp hs i) hl'
  rw [mul_comm 8 N,pow_mul,hn.pow_abs] at h₁
  have h₃ := one_add_mul_le_pow (show -2 ≤ x i ^ N - 1 by linarith [hn.pow_nonneg (x i)]) 8
  rw [show (1:ℝ) + (x i ^ N - 1) = x i ^ N by ring] at h₃
  norm_num at h₃
  have h₂ := sum_lower (fun j => x j ^ L) i
  simp only [abs_pow] at h₂
  linarith only [hf,h₁,h₂,powers_shrink hn hp hs hl,h₃]

variable [DecidableEq D] {A : Matrix D D ℂ}

theorem powers_unit (h : A.IsHermitian) (hb : 0 < b)
    (hs : (A^N).trace.re ≤ b^N) : ∑ i, (h.eigenvalues i / b)^N ≤ 1 := by
  simp only [div_pow,← sum_div,← spectral_real]
  exact (div_le_one (pow_pos hb _)).mpr hs

theorem diag_powers_le (h : A.IsHermitian) (hn : Even N) (hp : N ≠ 0)
    (hb : 0 < b) (hs : (A^N).trace.re ≤ b^N) (hl : N ≤ L) :
    ∑ i, ‖(A^L) i i‖ ≤ b^L := by
  have hg := powers_shrink hn hp (powers_unit h hb hs) hl
  simp only [abs_div,abs_of_pos hb,div_pow,← sum_div] at hg
  exact (spectral_diag h L).trans ((div_le_one (pow_pos hb _)).mp hg)

theorem trace_powers_le (h : A.IsHermitian) (hn : Even N) (hp : N ≠ 0)
    (hb : 0 < b) (hs : (A^N).trace.re ≤ b^N) (hl : N ≤ L) : ‖(A^L).trace‖ ≤ b^L :=
  (norm_sum_le _ _).trans (diag_powers_le h hn hp hb hs hl)

theorem trace_powers_ge [Nonempty D] (h : A.IsHermitian) (hn : Even N) (hp : N ≠ 0)
    (hb : 0 < b) (hs : (A^N).trace.re ≤ b^N) (hl : N ≤ L) (hl' : L ≤ 8*N) :
    16 * ((A ^ (2*N)).trace.re / b^(2*N)) - 15 ≤ |(A^L).trace.re| / b^L := by
  have hg := power_lower hn hp (powers_unit h hb hs) hl hl'
  simp only [div_pow,← sum_div,abs_div,abs_of_pos (pow_pos hb _)] at hg
  rw [spectral_real h,spectral_real h]
  exact hg

end QXY
