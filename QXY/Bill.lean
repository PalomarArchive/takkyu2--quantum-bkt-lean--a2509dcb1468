module

public import QXY.RangeTo
public import QXY.Peak
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Successive nested square bounds contribute only the differences of squared slopes. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Rough

open QXY.Ray

/-- Radius expressed as a side length to include the discrete boundary exactly. -/
def coverCost (H : ℝ) (W : ℕ) (d : ℝ) :=
  (1/(W:ℝ))^2 * bit (d ≤ 4*H*W)

def bill (H : ℝ) : ℕ → ℕ → ℝ → ℝ
  | 0, _, _ => 0
  | 1, W, d => coverCost H W d
  | k+2, W, d => 3/4 * coverCost H W d + bill H (k+1) (2*W) d

variable {i : Scale} {H d : ℝ} {A W : ℕ}

structure Budget (i : Scale) (A W : ℕ) (H : ℝ) : Prop where
  pos : 0 < W
  stretch : 0 < i.D
  coeff : i.D ≤ H
  margin : i.D*((A:ℝ)-1)+i.B+3/2 ≤ H*W

theorem Budget.next (h : Budget i A W H) : Budget i (A+W) (2*W) H := by
  refine ⟨by have := h.pos; omega,h.stretch,h.coeff,?_⟩
  push_cast
  linarith [h.margin,mul_le_mul_of_nonneg_right h.coeff (Nat.cast_nonneg W)]

theorem Budget.area (h : Budget i A W H) {t : ℕ} (ht : t < A+W)
    (hd : d ≤ 2*(i.D*t+i.B)+3) : d ≤ 4*H*W := by
  have he : (t:ℝ) + 1 ≤ (A:ℝ) + W := by exact_mod_cast ht
  linarith [mul_le_mul_of_nonneg_left he h.stretch.le,h.margin,
    mul_le_mul_of_nonneg_right h.coeff (Nat.cast_nonneg W)]

theorem bill_nn (H : ℝ) (k W : ℕ) (d : ℝ) : 0 ≤ bill H k W d := by
  induction k generalizing W with
  | zero => exact le_rfl
  | succ k ih =>
    have h : 0 ≤ coverCost H W d := mul_nonneg (sq_nonneg _) (bit_nn _)
    cases k
    · exact h
    exact add_nonneg (mul_nonneg (by norm_num) h) (ih _)

theorem bill_full (k : ℕ) (h : d ≤ 4*H*W) (hp : 0 ≤ H) (hw : 0 < W) :
    (1/(W:ℝ))^2 ≤ bill H (k+1) W d := by
  induction k generalizing W with
  | zero => rw [bill,coverCost,bit_true h,mul_one]
  | succ k ih =>
    rw [bill,coverCost,bit_true h,mul_one]
    have ht : d ≤ 4*H*(↑(2*W:ℕ):ℝ) := by
      push_cast
      exact h.trans (by nlinarith [mul_nonneg hp (Nat.cast_nonneg (α := ℝ) W)])
    refine le_trans ?_ (add_le_add_right (ih ht (by omega)) _)
    push_cast
    have : 0 < (W:ℝ) := by exact_mod_cast hw
    field_simp
    norm_num

theorem bill_peak (k : ℕ) (h : Budget i A W H) (t u : ℕ) (h₁ : t ≤ u+1)
    (h₂ : u ≤ t+1) (hd : d ≤ 2*(i.D*(min t u:ℕ)+i.B)+3) :
    (peak k A W t - peak k A W u)^2 ≤ bill H k W d := by
  induction k generalizing A W with
  | zero => simp [peak,bill]
  | succ k ih =>
    by_cases hh : min t u < A+W
    · exact (peak_head k A h.pos h₁ h₂ hh).trans
        (bill_full k (h.area hh hd) (h.stretch.le.trans h.coeff) h.pos)
    rw [peak_tail k (by omega : A+W ≤ t),peak_tail k (by omega : A+W ≤ u)]
    refine (ih h.next).trans ?_
    cases k with
    | zero => exact bill_nn _ 1 _ _
    | succ k =>
      rw [bill.eq_3]
      exact le_add_of_nonneg_left (mul_nonneg (by norm_num)
        (mul_nonneg (sq_nonneg _) (bit_nn _)))

end QXY.Rough
