module

public import QXY.CubicPrice
public import QXY.CubicSeries
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The signed Taylor remainder for one insertion on an ordered face. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Cascade

open QXY.Mark QXY.Ray QXY.Polar

variable {I : Type} {S T A B : Finset I} {i j : I} {w f g e d : I → ℝ} {b : I → I → ℝ}
    {m l : ℕ} {x y z : ℝ}

variable {J : Type} {U : Finset J} {q : J → ℝ} {X : J → I → ℝ} {M : ℝ}
variable {F : Mark.Field I} {t : I → ℝ}
variable {Y : J → Finset I} {R a : ℝ}

namespace SliceTest
variable (h : SliceTest F S i U q Y w M R)
include h

theorem piece (hc : |F.c|+R < 1) (k : ℕ) :
    |termCoeff F.c (k+2)/divisor k * avg U q (fun A => deltaOn (degree F (k+2)) i (Y A))| ≤
      termCoeff |F.c| (k+2)*R^(k+2+1)*fraction k*M := by
  have hr := h.width
  have hd : 0 < divisor k := by unfold divisor; positivity
  have hx : |F.c| < 1 := by linarith
  have hn := coeff_pos (abs_nonneg _) hx (k+2)
  rw [abs_mul,abs_div,coeff_abs hx,abs_of_pos hd]
  refine le_trans (mul_le_mul_of_nonneg_left (h.degree_bound (m:=k+2) (by omega))
    (div_nonneg hn hd.le)) ?_
  have ht : tariff (k+2+1) ≤ divisor k*fraction k := fraction_le k
  refine le_trans (b:=termCoeff |F.c| (k+2)/divisor k *
    (R^(k+2+1) * (M*(divisor k*fraction k)))) ?_ ?_
  · exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left ht h.nn) (pow_nonneg hr _)) (div_nonneg hn hd.le)
  exact le_of_eq (by field_simp)

theorem higher_bound (hc : |F.c| ≤ a) (ha : a+R < 1) :
    |avg U q (fun A => deltaOn (third F) i (Y A))| ≤ remainderPrice a R*M := by
  have ht : |F.c|+R < 1 := by linarith
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (remainder_mono (abs_nonneg _)
    hc h.width ha) h.nn)
  have hh := (price_series (abs_nonneg _) h.width ht).mul_right M
  have he := h.signed ht
  apply abs_le.mpr
  constructor
  · exact hasSum_le (fun k => (abs_le.mp (h.piece ht k)).1) hh.neg he
  exact hasSum_le (fun k => (abs_le.mp (h.piece ht k)).2) he hh

end SliceTest

end QXY.Cascade
