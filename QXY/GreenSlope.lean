module

public import QXY.GreenProfile
public import QXY.NormalHeight
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! An inverse-radius bound on increments, uniform in the outer radius. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Rings

open QXY.Ray

variable {m h r n : ℕ} {x y : Plane} {z a b L : ℝ} {i j : ℕ} {v : ℕ → ℝ}

def kernel (r a : ℝ) := 15/38 * (1/a^2-r^3*(1/a^5))
def fee (r : ℝ) (m : ℕ) :=
  spacing m + |kernel r (m+1)-kernel r m| * excursion m +
    (2*m+1:ℝ)*kernel r (m+1)

theorem kernel_nn {t : ℝ} (ha : 0 < a) (ht : t ≤ a) (hp : 0 ≤ t) :
    0 ≤ kernel t a := by
  apply mul_nonneg (by norm_num)
  apply sub_nonneg.mpr
  field_simp
  exact pow_le_pow_left₀ hp ht _

theorem wedge_charge (hr : 1 ≤ r) (hm : r ≤ m) (h : ℕ) :
    charge (wedge r h) m ≤ fee r m := by
  have hu : |wedge r h (m+1) - wedge r h m| ≤ |kernel r (m+1) - kernel r m| := by
    rw [wedge,wedge,Nat.cast_add_one]
    have hcl (x y : ℝ) : |max 0 x - max 0 y| ≤ |x-y| := by
      rw [max_def,max_def]
      split_ifs <;> rw [abs_le] <;> constructor <;>
        linarith [le_abs_self (x-y),neg_le_abs (x-y)]
    refine (hcl _ _).trans_eq ?_
    congr 1
    unfold dip kernel
    ring
  have hv : wedge r h (m+1) ≤ kernel r (m+1) := by
    rw [wedge,Nat.cast_add_one]
    refine max_le (kernel_nn (by positivity)
      (by exact_mod_cast (show r ≤ m+1 by omega)) (by positivity)) ?_
    unfold dip kernel
    linarith [show 0 ≤ 1/(h:ℝ)^2 by positivity]
  exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_right hu (excursion_nn _)))
    (mul_le_mul_of_nonneg_left hv (by positivity))

theorem kernel_gap {t : ℝ} (ha : 0 < a) (ht : t ≤ a) (hp : 0 ≤ t) :
    |kernel t (a+1) - kernel t a| ≤ 15/38 * (3/a^3) := by
  have h₁ : 0 ≤ 1/a^5-1/(a+1)^5 :=
    sub_nonneg.mpr (one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_left₀ ha.le (by linarith) _))
  have h₂ := mul_nonneg (pow_nonneg hp 3) h₁
  have h₃ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hp ht 3) h₁
  have h₄ : 1/a^2-1/(a+1)^2 ≤ 3/a^3 := by
    field_simp
    apply sub_nonneg.mp
    ring_nf
    positivity
  have h₅ : 1/(a+1)^2 - 1/a^2 + a^3*(1/a^5-1/(a+1)^5) ≤ 3/a^3 := by
    field_simp
    apply sub_nonneg.mp
    ring_nf
    positivity
  unfold kernel
  apply abs_le.mpr
  constructor <;> linarith only [h₂,h₃,h₄,h₅]

theorem excursion_le (hm : 1 ≤ a) :
    max (mean2 a) (a^2 - mean2 a) ≤ 2/3*a^2 := by
  unfold mean2
  apply max_le <;> nlinarith

theorem fee_le {t : ℝ} (hm : 1 ≤ (m:ℝ)) (ht : t ≤ m) (hp : 0 ≤ t) :
    fee t m ≤ 13/5/(m:ℝ) := by
  have ha : (0:ℝ) < m := by linarith
  have hz : kernel t (m+1) ≤ 15/38*(1/((m:ℝ)+1)^2) := by
    unfold kernel
    linarith [show 0 ≤ t^3*(1/((m:ℝ)+1)^5) by positivity]
  have h₁ := mul_le_mul (kernel_gap ha ht hp) (excursion_le hm) (excursion_nn m) (by positivity)
  have h₂ := mul_le_mul_of_nonneg_left hz (by positivity : (0:ℝ) ≤ 2*m+1)
  unfold fee
  refine (add_le_add (add_le_add le_rfl h₁) h₂).trans ?_
  unfold spacing
  field_simp
  apply sub_nonneg.mp
  ring_nf
  positivity

end QXY.Rings
