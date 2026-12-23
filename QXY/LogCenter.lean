module

public import QXY.StarField
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Expansion around the midpoint, keeping the first and second coefficients exact. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Polar

open QXY.Mark QXY.Ray
variable {I : Type} {S T A B : Finset I} {i j k : I} {F : Mark.Field I}
variable {a b c x y z R D W : ℝ} {f g w : Finset I → ℝ}


def termCoeff (c : ℝ) (k : ℕ) := ((1/(1-c))^(k+1)+(-1/(1+c))^(k+1))/2

def riseRate (c : ℝ) := termCoeff c 0
def curvature (c : ℝ) := termCoeff c 1

theorem coeff_pos (ha : 0 ≤ a) (ha' : a < 1) (k : ℕ) : 0 ≤ termCoeff a k := by
  have hb : 0 < 1-a := by linarith
  have hd : |(-1/(1+a))^(k+1)| ≤ (1/(1-a))^(k+1) := by
    rw [abs_pow,abs_div,abs_of_pos (by positivity : 0 < 1+a),abs_neg,abs_one]
    exact pow_le_pow_left₀ (by positivity) (one_div_le_one_div_of_le hb (by linarith)) _
  unfold termCoeff
  linarith [(abs_le.mp hd).1]

theorem coeff_abs (hc : |c| < 1) (k : ℕ) :
    |termCoeff c k| = termCoeff |c| k := by
  have hp := coeff_pos (abs_nonneg _) hc k
  rcases le_total 0 c with h|h
  · rw [abs_of_nonneg h] at hp ⊢
    exact abs_of_nonneg hp
  have hn : termCoeff (-c) k = (-1:ℝ)^(k+1) * termCoeff c k := by
    unfold termCoeff
    rw [← mul_div_assoc,mul_add,← mul_pow,← mul_pow,sub_neg_eq_add,← sub_eq_add_neg]
    rw [show (-1:ℝ)*(-1/(1+c))=1/(1+c) by ring,← mul_div_assoc,neg_one_mul]
    ring
  rw [← abs_of_nonneg hp,abs_of_nonpos h,hn,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]

theorem log_sides (h : |c|+|x| < 1) :
    |1/(1-c)*x| < 1 ∧ |-1/(1+c)*x| < 1 := by
  have hh := abs_nonneg x
  have ha := le_abs_self c
  have hb := neg_le_abs c
  rw [abs_mul,abs_div,abs_of_pos (show 0 < 1-c by linarith),abs_one,
    abs_mul,abs_div,abs_of_pos (show 0 < 1+c by linarith),abs_neg,abs_one,
    div_mul_eq_mul_div,one_mul,div_mul_eq_mul_div,one_mul,
    div_lt_one (by linarith),div_lt_one (by linarith)]
  constructor <;> linarith

theorem log_series (h : |c|+|x| < 1) :
    HasSum (fun k : ℕ => termCoeff c k * x^(k+1)/((k:ℝ)+1)) (logAmp c-logAmp (c+x)) := by
  obtain ⟨ha,hb⟩ := log_sides h
  have h₁ : 0 < 1 - 1/(1-c)*x := by linarith [le_abs_self (1/(1-c)*x)]
  have h₂ : 0 < 1 - -1/(1+c)*x := by linarith [le_abs_self (-1/(1+c)*x)]
  have h₃ : 0 < 1-c := by linarith [abs_nonneg x,le_abs_self c]
  have h₄ : 0 < 1+c := by linarith [abs_nonneg x,neg_le_abs c]
  have he : 1-(c+x)^2 = (1-c^2) * ((1-1/(1-c)*x)*(1- -1/(1+c)*x)) := by
    field_simp
    ring
  have hp : 0 < 1-c^2 := by nlinarith [mul_pos h₃ h₄]
  rw [logAmp,logAmp,he,Real.log_mul hp.ne' (mul_pos h₁ h₂).ne',Real.log_mul h₁.ne' h₂.ne']
  have ht := ((Real.hasSum_pow_div_log_of_abs_lt_one ha).add
    (Real.hasSum_pow_div_log_of_abs_lt_one hb)).mul_left (1/2)
  convert ht using 1
  · funext k
    simp only [termCoeff,mul_pow]
    ring
  ring

theorem tangent_series (h : |c|+|x| < 1) :
    HasSum (fun k : ℕ => termCoeff c k * x^k) (riseRate (c+x)) := by
  obtain ⟨ha,hb⟩ := log_sides h
  have h₁ : 0 < 1-c := by linarith [abs_nonneg x,le_abs_self c]
  have h₂ : 0 < 1+c := by linarith [abs_nonneg x,neg_le_abs c]
  have ht := (((hasSum_geometric_of_abs_lt_one ha).mul_left (1/(1-c))).add
    ((hasSum_geometric_of_abs_lt_one hb).mul_left (-1/(1+c)))).mul_left (1/2)
  convert ht using 1
  · funext k
    simp only [termCoeff,mul_pow,pow_succ]
    ring
  rw [riseRate,termCoeff,pow_one,pow_one,
    show 1-1/(1-c)*x = (1-(c+x))/(1-c) by field_simp; ring,
    show 1- -1/(1+c)*x = (1+(c+x))/(1+c) by field_simp; ring,inv_div,inv_div]
  have h₃ : 0 < 1-(c+x) := by linarith [le_abs_self c,le_abs_self x]
  have h₄ : 0 < 1+(c+x) := by linarith [neg_le_abs c,neg_le_abs x]
  field_simp

end QXY.Polar
