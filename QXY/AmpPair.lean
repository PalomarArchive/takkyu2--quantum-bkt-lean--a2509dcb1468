module

public import QXY.FieldCharge
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A two-point inequality for the logarithm of the spin amplitude. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Polar

open QXY.Mark QXY.Ray

variable {a b x y u v w z h : ℝ}


theorem pos_core (hx : |x| < 1) : 0 < 1-x^2 := by
  rw [← sq_abs]; nlinarith [abs_nonneg x]

theorem logAmp_neg (x : ℝ) : logAmp (-x) = logAmp x := by simp [logAmp]

theorem logAmp_order (hx : |x| < 1) (h : |y| ≤ |x|) : logAmp x ≤ logAmp y := by
  have ht := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs,sq_abs] at ht
  exact div_le_div_of_nonneg_right
    (Real.log_le_log (pos_core hx) (sub_le_sub_left ht _)) (by norm_num)

theorem product_amp (u v : ℝ) : 16*((1-u^2)*(1-v^2)) =
    (4-(u+v)^2-(u-v)^2)^2 - 4*(u+v)^2*(u-v)^2 := by ring

theorem logAmp_pair (hx : |x| < 1) (hy : |y| < 1)
    (hc : |a+b| ≤ |x+y|) (hw : |a-b| ≤ |x-y|) :
    logAmp x+logAmp y ≤ logAmp a+logAmp b := by
  have ht : |a+b|+|a-b| < 2 := by
    apply (add_le_add hc hw).trans_lt
    rw [abs_lt] at hx hy
    rcases le_total 0 (x+y) with hp|hp <;> rcases le_total 0 (x-y) with hm|hm <;>
      first | rw [abs_of_nonneg hp,abs_of_nonneg hm];linarith
            | rw [abs_of_nonneg hp,abs_of_nonpos hm];linarith
            | rw [abs_of_nonpos hp,abs_of_nonneg hm];linarith
            | rw [abs_of_nonpos hp,abs_of_nonpos hm];linarith
  have ha : |a| < 1 := by
    rw [abs_lt]; constructor <;> linarith [le_abs_self (a+b),le_abs_self (a-b),
      neg_le_abs (a+b),neg_le_abs (a-b)]
  have hb : |b| < 1 := by
    rw [abs_lt]; constructor <;> linarith [le_abs_self (a+b),le_abs_self (a-b),
      neg_le_abs (a+b),neg_le_abs (a-b)]
  rw [logAmp,logAmp,logAmp,logAmp,← add_div,← add_div,
    ← Real.log_mul (pos_core hx).ne' (pos_core hy).ne',
    ← Real.log_mul (pos_core ha).ne' (pos_core hb).ne']
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply Real.log_le_log (mul_pos (pos_core hx) (pos_core hy))
  apply le_of_mul_le_mul_left _ (by norm_num : (0:ℝ)<16)
  rw [product_amp,product_amp]
  have hs := pow_le_pow_left₀ (abs_nonneg _) hc 2
  have hd := pow_le_pow_left₀ (abs_nonneg _) hw 2
  rw [sq_abs,sq_abs] at hs hd
  exact sub_le_sub (pow_le_pow_left₀ (by nlinarith [pos_core hx,pos_core hy])
    (by linarith) 2) (mul_le_mul (by linarith) hd (sq_nonneg _) (by positivity))

theorem logAmp_middle (ha : |a| < 1) (hb : |b| < 1) (h : 2*z=a+b) :
    logAmp a + logAmp b ≤ 2*logAmp z := by
  rw [two_mul]
  exact logAmp_pair ha hb (by rw [← two_mul,h]) (by rw [sub_self,abs_zero]; exact abs_nonneg _)

theorem logAmp_down (hv : |v| < 1) (ha : |a| < 1) (hh : 0 ≤ h) (hle : a ≤ v-2*h) :
    logAmp a-logAmp (a+2*h) ≤ logAmp (v-2*h)-logAmp v := by
  have hi := logAmp_pair ha hv (a:=a+2*h) (b:=v-2*h) (by rw [show a+2*h+(v-2*h)=a+v by ring])
    (by rw [abs_le]; constructor <;> linarith [neg_le_abs (a-v)])
  linarith

end QXY.Polar
