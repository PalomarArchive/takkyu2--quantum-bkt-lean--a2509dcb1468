module

public import QXY.ExponentialChecks
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Exact evaluation of both logarithmic charges and the contribution of higher powers. -/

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

namespace RQ

def rad (X : RQ) := nat 1-X.sqr
def rate (X : RQ) := X/X.rad
def curve (X : RQ) := (nat 1+X.sqr)/X.rad.sqr
def third (X : RQ) := ((nat 1/(nat 1-X)).cube-(nat 1/(nat 1+X)).cube)/nat 2
def extraSlope (X Z : RQ) := (X+Z).rate - X.rate - X.curve*Z
def residue (X Z : RQ) :=
  ((⟨16,25⟩:RQ)*X.extraSlope Z+(⟨51,500⟩:RQ)*(X.third*Z.sqr))*Z
def fees (X Z : RQ) := X.curve/nat 2 * Z.sqr + X.residue Z
def charge (X Y : RQ) := nat 2*X.rate*Y
def lastFee (X Y Z : RQ) := X.fees (Y*Z)+X.charge Y*(Z-nat 1)
def earn (X Y Z P : RQ) :=
  let w := Z-nat 1
  X.rate*w*Y + (nat 3*X.curve*w.sqr-P.sqr)/nat 4*Y.sqr + X.rate.sqr/nat 3 + X.residue (Y*Z)

theorem Is.rad (hx : X.Is x) : X.rad.Is (1-x^2) := one.sub hx.sqr

theorem Is.rate (hx : X.Is x) (hc : |x| < 1) : X.rate.Is (riseRate x) := by
  rw [rate_eq hc]
  exact hx.div hx.rad

theorem Is.curve (hx : X.Is x) (hc : |x| < 1) : X.curve.Is (curvature x) := by
  rw [curved_eq hc]
  exact (one.add hx.sqr).div hx.rad.sqr

theorem Is.third (hx : X.Is x) : X.third.Is (termCoeff x 2) := by
  have he : termCoeff x 2 = ((1/(1-x))^3-(1/(1+x))^3)/2 := by
    unfold termCoeff; ring
  rw [he]
  exact ((one.div (one.sub hx)).cube.sub (one.div (one.add hx)).cube).div two

theorem Is.residue (hx : X.Is a) (hz : Z.Is R) (ha : |a| < 1) (hr : |a+R| < 1) :
    (X.residue Z).Is (remainderPrice a R) := by
  have hp : (X.extraSlope Z).Is (excessSlope a R) :=
    (((hx.add hz).rate hr).sub (hx.rate ha)).sub ((hx.curve ha).mul hz)
  have h₁ : Is ⟨16,25⟩ (16/25) := fun _ => by norm_num [value]
  have h₂ : Is ⟨51,500⟩ (51/500) := fun _ => by norm_num [value]
  exact ((h₁.mul hp).add (h₂.mul (hx.third.mul hz.sqr))).mul hz

theorem Is.fees (hx : X.Is a) (hz : Z.Is R) (ha : |a| < 1) (hr : |a+R| < 1) :
    (X.fees Z).Is (errorBase a R) :=
  (((hx.curve ha).div two).mul hz.sqr).add (hx.residue hz ha hr)

theorem Is.charge (hx : X.Is a) (hy : Y.Is H) (ha : |a| < 1) :
    (X.charge Y).Is (marginal a H) := (two.mul (hx.rate ha)).mul hy

theorem Is.lastFee (hx : X.Is a) (hy : Y.Is H) (hz : Z.Is W)
    (ha : |a| < 1) (hr : |a+H*W| < 1) : (X.lastFee Y Z).Is (stopFee a H W) :=
  (hx.fees (hy.mul hz) ha hr).add ((hx.charge hy ha).mul (hz.sub one))

theorem Is.earn (hx : X.Is a) (hy : Y.Is H) (hz : Z.Is W) (hp : A'.Is P)
    (ha : |a| < 1) (hr : |a+H*W| < 1) : (X.earn Y Z A').Is (topBill a H W P) := by
  have hl := hx.rate ha
  have hw := hz.sub one
  have he := (((((three.mul (hx.curve ha)).mul hw.sqr).sub hp.sqr).div four).mul hy.sqr)
  exact ((((hl.mul hw).mul hy).add he).add (hl.sqr.div three)).add
    (hx.residue (hy.mul hz) ha hr)

end RQ

end QXY.Cascade
