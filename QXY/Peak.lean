module

public import QXY.Patch
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A height on consecutive dyadic annuli, affine on each part and constant at both ends. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Rough

open QXY.Ray

def tipHat (A W t : ℕ) : ℕ := min W (A+W-t)

def peak : ℕ → ℕ → ℕ → ℕ → ℝ
  | 0, _, _, _ => 0
  | k+1, A, W, t => (tipHat A W t:ℝ)/W + peak k (A+W) (2*W) t

def stop : ℕ → ℕ → ℕ → ℕ
  | 0, A, _ => A
  | k+1, A, W => stop k (A+W) (2*W)

variable {k A W t u : ℕ}

theorem stop_formula (k A W : ℕ) : stop k A W + W = A + 2^k * W := by
  induction k generalizing A W with
  | zero => simp [stop]
  | succ k ih =>
    rw [stop,pow_succ,mul_assoc]
    have := ih (A+W) (2*W)
    omega

theorem stop_next (k A W : ℕ) : A ≤ stop k A W := by
  have := stop_formula k A W
  have := Nat.le_mul_of_pos_left W (show 0 < 2^k by positivity)
  omega

theorem peak_full (k : ℕ) (hw : 0 < W) (ht : t ≤ A) : peak k A W t = k := by
  induction k generalizing A W with
  | zero => simp [peak]
  | succ k ih =>
    rw [peak,ih (by omega) (by omega),show tipHat A W t = W by unfold tipHat; omega,
      div_self (by exact_mod_cast hw.ne'),Nat.cast_succ,add_comm]

theorem peak_zero (hw : stop k A W ≤ t) : peak k A W t = 0 := by
  induction k generalizing A W with
  | zero => rfl
  | succ k ih =>
    rw [stop] at hw
    have := stop_next k (A+W) (2*W)
    rw [peak,ih hw,show tipHat A W t = 0 by unfold tipHat; omega]
    simp

theorem peak_grid (k A t : ℕ) (hw : 0 < W) : ∃ l : ℤ, peak k A W t = (l:ℝ)/(2^k * W) := by
  induction k generalizing A W with
  | zero => exact ⟨0,by simp [peak]⟩
  | succ k ih =>
    obtain ⟨l,h⟩ := ih (A+W) (W := 2*W) (by positivity)
    refine ⟨(tipHat A W t:ℤ)*2^(k+1)+l,?_⟩
    rw [peak,h]
    have : (0:ℝ) < W := by exact_mod_cast hw
    push_cast
    rw [pow_succ]
    field_simp

theorem tipHat_step (A W : ℕ) (h : t ≤ u+1) (h' : u ≤ t+1) :
    |(tipHat A W t:ℝ) - tipHat A W u| ≤ 1 := by
  exact_mod_cast (show |(tipHat A W t:ℤ) - tipHat A W u| ≤ 1 by
    unfold tipHat
    rw [abs_le]
    omega)

theorem peak_head (k A : ℕ) (hw : 0 < W) (h : t ≤ u+1) (h' : u ≤ t+1)
    (hm : min t u < A+W) :
    (peak (k+1) A W t - peak (k+1) A W u)^2 ≤ (1/(W:ℝ))^2 := by
  rw [peak,peak,peak_full k (by omega) (by omega),peak_full k (by omega) (by omega),
    add_sub_add_right_eq_sub,← sub_div,← sq_abs,abs_div,abs_of_nonneg (show 0 ≤ (W:ℝ) by positivity)]
  exact pow_le_pow_left₀ (div_nonneg (abs_nonneg _) (Nat.cast_nonneg _))
    (div_le_div_of_nonneg_right (tipHat_step A W h h') (Nat.cast_nonneg _)) 2

theorem peak_tail (k : ℕ) (h : A+W ≤ t) :
    peak (k+1) A W t = peak k (A+W) (2*W) t := by
  simp [peak,show tipHat A W t = 0 by unfold tipHat; omega]

end QXY.Rough
