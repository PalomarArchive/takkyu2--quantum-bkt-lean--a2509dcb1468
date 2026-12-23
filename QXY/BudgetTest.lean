module

public import QXY.TailCharge
public import QXY.CutoffNumbers
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Sufficient inequalities involving only rational numbers for a unit-height half-thinning rule. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Polar

open QXY.Mark QXY.Ray
variable {I : Type} {S T A B : Finset I} {i j k : I} {F : Mark.Field I}
variable {a b c x y z R D W : ℝ} {f g w : Finset I → ℝ}

variable {P : Budget} {H : Fund P} {h A₀ A₁ : ℝ}

theorem exp_fee (hx : z ≤ x)
    (hp : 0 ≤ x) (ht : x < 64) (hb : (1/(1-x/64))^64 ≤ y) :
    Real.exp z ≤ y :=
  (Real.exp_le_exp.mpr hx).trans (Field.exp_fence (k:=64) (by decide) hp (by norm_num; exact ht)
    (by norm_num only [Nat.cast_ofNat]; exact hb))

theorem rational_box (hF : ∀ V, Ordered F V) (hc : |F.c| ≤ a) (hh : F.h ≤ h)
    (hr : 0 ≤ R) (he : a+R < 1) (hw : P.W*h ≤ R) (hu : H.u = 1/2)
    (hd : Real.exp (debit a R) ≤ A₀) (hg : Real.exp (credit a R) ≤ 1/2+H.β)
    (ht : (P.y*A₀)^2 ≤ (2*(P.y-1))^2*(1-a^2)) :
    H.Box F.weight := by
  have hs := P.slope
  have hy : 1 < P.y := by linarith
  have hv : |F.c| < 1 := by linarith
  have hp : 0 ≤ P.W := by
    linarith [P.basic,mul_nonneg (zero_le_two.trans hs) (Nat.cast_nonneg (α:=ℝ) P.K)]
  have hm : P.y*A₀ ≤ 2*(P.y-1)*Real.exp (logAmp F.c) := by
    apply le_of_sq_le_sq _ (mul_nonneg (by linarith) (Real.exp_pos _).le)
    rw [mul_pow (2*(P.y-1)),Field.exp_logAmp _ hv,Real.sq_sqrt (pos_core hv).le]
    exact ht.trans (mul_le_mul_of_nonneg_left
      (sub_le_sub_left (by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hc _) _)
      (sq_nonneg _))
  have hn : P.y*H.u ≤ (P.y-1)*Real.exp (logAmp F.c - debit a R) := by
    rw [Real.exp_sub,← mul_div_assoc,le_div_iff₀ (Real.exp_pos _),hu]
    linarith only [hm,mul_le_mul_of_nonneg_left hd (zero_le_two.trans hs)]
  have hx : H.u < Real.exp (logAmp F.c - debit a R) := by
    apply lt_of_mul_lt_mul_left _ (show 0 ≤ P.y-1 by linarith)
    linarith only [hn,hu]
  refine ordered_box hF ⟨H.blank,hy.le,hx,by linarith only [hn]⟩ he
    ((mul_le_mul_of_nonneg_left hh hp).trans hw) hc (sub_nonneg.mpr hx.le) ?_
  rw [Real.exp_add,Field.exp_logAmp _ hv,hu,sub_le_iff_le_add,add_comm]
  exact (mul_le_of_le_one_left (Real.exp_pos _).le
    (Real.sqrt_le_iff.mpr ⟨zero_le_one,by linarith [sq_nonneg F.c]⟩)).trans hg

end QXY.Polar
