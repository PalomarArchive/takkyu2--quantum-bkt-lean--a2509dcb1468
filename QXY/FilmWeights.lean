module

public import QXY.FilmOutside
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Split the moment comparison into natural positive and negative parts after a common exponential shift. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Mosaic

open QXY.Ray QXY.Pulse Real

variable {a b c d k l n i j r s : ℕ} {x y z t h u v q : ℝ}
variable {A B : List Dot} {o : Dot} {f g : Dot → ℝ}

open Window

structure Tilt where
  angle : ℕ
  cost : ℕ

namespace Tilt
variable (T : Tilt)

def H := (T.angle:ℝ)/100
def rate := width T.cost
def factor (d : ℕ) := negExp (T.angle^2*(1000-d)) 10000000

theorem factor_bound (hd : d ≤ 1000) :
    (T.factor d).Holds (exp (T.H^2*(width d-1))) := by
  have hx := negExp_holds (T.angle^2*(1000-d)) (show 0 < 10000000 by decide)
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_sub hd,Nat.cast_ofNat,Nat.cast_ofNat] at hx
  unfold factor
  convert hx using 2
  unfold H width; ring

def red (o : Dot) := (T.factor o.d).hi - (T.factor T.cost).lo
def blue (o : Dot) := (T.factor T.cost).lo - (T.factor o.d).hi

def plus (o : Dot) := read (T.red o)
def minus (o : Dot) := read (T.blue o)

theorem plus_nn (o : Dot) : 0 ≤ T.plus o := read_nn _
theorem minus_nn (o : Dot) : 0 ≤ T.minus o := read_nn _

theorem read_gap (a b : ℕ) : read a-read b = read (a-b)-read (b-a) := by
  rcases le_total a b with h|h
  · rw [Nat.sub_eq_zero_of_le h,read,read,read,read,Nat.cast_zero,Nat.cast_sub h]
    ring
  rw [Nat.sub_eq_zero_of_le h,read,read,read,read,Nat.cast_zero,Nat.cast_sub h]
  ring

theorem gap (hc : T.cost ≤ 1000) (ho : o.Proper) :
    exp (T.H^2*(o.damp-1))-exp (T.H^2*(T.rate-1)) ≤ T.plus o - T.minus o := by
  rw [plus,minus,red,blue,← read_gap]
  exact sub_le_sub (T.factor_bound (ho.2.1.trans (by decide))).2 (T.factor_bound hc).1

theorem converted (ha : Good A) (hc : T.cost ≤ 1000)
    (h : canvas A T.plus x ≤ canvas A T.minus x) :
    ha.film.moment x T.H ≤ exp (T.H^2*T.rate)*ha.film.weight x := by
  have hh (d : ℝ) : exp (T.H^2*(d-1)) = exp (-T.H^2)*exp (T.H^2*d) := by
    rw [← exp_add]; congr 1; ring
  apply le_of_mul_le_mul_left _ (exp_pos (-T.H^2))
  rw [← sub_nonpos]
  refine le_trans ?_ (sub_nonpos.mpr h)
  unfold canvas collect Pixel.moment Pixel.weight
  simp only [mul_sum,← sum_sub_distrib]
  refine sum_le_sum fun i _ => ?_
  have hv := mul_le_mul_of_nonneg_right (T.gap hc (ha.index i)) ((A.get i).light_nn x)
  rw [hh,hh,sub_mul,sub_mul,mul_assoc,mul_assoc] at hv
  exact hv

end Tilt

end QXY.Mosaic
