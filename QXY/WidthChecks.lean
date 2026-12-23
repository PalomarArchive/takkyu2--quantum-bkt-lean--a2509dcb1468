module

public import QXY.ChargeChecks
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Clear the amplitude and exponential denominators in each step of the width recurrence. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Cascade

open QXY.Mark QXY.Ray QXY.Polar

variable {I : Type} {S T A B : Finset I} {i j : I} {w f g e d : I → ℝ} {b : I → I → ℝ}
    {m l : ℕ} {x y z : ℝ}
variable {M u r p a v D R : ℝ} {q φ ψ : Finset I → ℝ} {F : Mark.Field I}
  {t : I → ℝ} {k : I}
open Real
variable {W G C P V H L U : ℝ}

variable {N J K D₀ m₀ k₀ : ℕ} {a₀ : ℝ}
variable {A' B' C' X Y Z : RQ} {a₁ a₂ b₁ b₂ : ℝ}

open RQ

def extent (N j : ℕ) (V C : ℝ) :=
  let P := (N:ℝ)-j
  V-P+extra C (V-P) P

def roomQ (N j : ℕ) (V C : RQ) :=
  let P := nat N-nat j
  V-P+C*P.sqr/(nat 4*(nat 2-C*(V-P)))

theorem room_eval (hv : Y.Is V) (hc : X.Is C) (N j : ℕ) :
    (roomQ N j Y X).Is (extent N j V C) := by
  have he := (whole N).sub (whole j)
  have hw := hv.sub he
  exact hw.add ((hc.mul he.sqr).div (RQ.four.mul (two.sub (hc.mul hw))))

theorem amp_square (hx : |x| < 1) : exp (logAmp x)^2 = 1-x^2 := by
  rw [Mark.Field.exp_logAmp _ hx,Real.sq_sqrt (pos_core hx).le]

theorem fits_squared (ha : |a| < 1) (hu : 0 < u) (hw : (N:ℝ) ≤ V)
    (hc : 0 ≤ C) (he : C*V < 2)
    (hp : (u*exp (errorBase a (H*W) + C/2*V)*extent N m V C)^2 < (V-N)^2*(1-a^2)) :
    Fits N m V (premium a H u W) C := by
  have hh : 0 ≤ (V-N)*exp (logAmp a) := mul_nonneg (sub_nonneg.mpr hw) (exp_pos _).le
  rw [← amp_square ha,← mul_pow] at hp
  have hl := lt_of_pow_lt_pow_left₀ 2 hh hp
  refine ⟨hw,by unfold premium; positivity,hc,he,?_⟩
  change premium a H u W*exp (C/2*V)*extent N m V C < _
  rw [premium,div_mul_eq_mul_div,div_mul_eq_mul_div,div_lt_iff₀ (exp_pos _),
    mul_assoc u,← exp_add]
  exact hl

def rungTest (N m : ℕ) (A H U W V : RQ) : Bool :=
  let C := A.charge H
  let cost := A.fees (H*W)+C/nat 2*V
  W.below V && (A+H*W).smaller (nat 1) && (C*V).smaller (nat 2) &&
    (U*cost.boundExp*roomQ N (m+1) V C).sqr.smaller ((V-nat N).sqr*A.rad)

theorem rung_valid (ha : X.Is a) (hh : Y.Is H) (hu : Z.Is u) (hw : A'.Is W) (hv : B'.Is V)
    (hc : Cell a₀ a H u) (hN : (N:ℝ) ≤ W)
    (ht : rungTest N m X Y Z A' B' = true) : Rung N m a H u W V := by
  simp only [rungTest,Bool.and_eq_true] at ht
  obtain ⟨⟨⟨h₁,h₂⟩,h₃⟩,h₄⟩ := ht
  have he := hw.le hv h₁
  have hr := (ha.add (hh.mul hw)).lt one h₂
  have hp : |a| < 1 := by rw [abs_of_nonneg hc.nn]; exact hc.ceiling
  have hz : |a+H*W| < 1 := by
    rw [abs_of_nonneg (add_nonneg hc.nn (mul_nonneg hc.pitch ((Nat.cast_nonneg _).trans hN)))]
    exact hr
  have hd := ha.charge hh hp
  refine ⟨he,hr,fits_squared hp hc.blank (hN.trans he)
    (mul_nonneg (mul_nonneg (by norm_num) (coeff_pos hc.nn hc.ceiling _)) hc.pitch)
    ((hd.mul hv).lt two h₃) ?_⟩
  have hg := (ha.fees (hh.mul hw) hp hz).add ((hd.div two).mul hv)
  exact ((hu.above.mul hg.expBound).mul (room_eval hv hd N (m+1)).above).sqr.lt
    ((hv.sub (whole N)).sqr.mul ha.rad) h₄

end QXY.Cascade
