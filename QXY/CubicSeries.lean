module

public import QXY.PowerMoments
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Exchange the finite signed averages and the convergent series of degrees. -/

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

def divisor (k : ℕ) := (↑(k+2):ℝ)+1

namespace SliceTest
variable (h : SliceTest F S i U q Y w M R)
include h

theorem individual (hc : |F.c|+R < 1) (ht : T ⊆ S) :
    HasSum (fun k => termCoeff F.c (k+2)/divisor k * degree F (k+2) T) (third F T) := by
  have hg := hasSum_sum (s:=T)
    (f:=fun j (k : ℕ) => termCoeff F.c (k+2) * swing F j T^(k+2+1)/divisor k)
    (a:=fun j => higher F.c (swing F j T))
    (fun j _ => higher_series (by linarith [h.sweep_range ht j]))
  refine hg.congr_fun fun k => ?_
  rw [degree,mul_sum]
  exact sum_congr rfl fun _ _ => by ring

theorem signed (hc : |F.c|+R < 1) :
    HasSum (fun k => termCoeff F.c (k+2)/divisor k *
      avg U q (fun A => deltaOn (degree F (k+2)) i (Y A)))
      (avg U q (fun A => deltaOn (third F) i (Y A))) := by
  have hg := hasSum_sum (s:=U)
    (f:=fun A k => q A*(termCoeff F.c (k+2)/divisor k * degree F (k+2) (insert i (Y A)) -
                        termCoeff F.c (k+2)/divisor k * degree F (k+2) (Y A)))
    (a:=fun A => q A * deltaOn (third F) i (Y A))
    (fun A ha => ((h.individual hc (insert_subset h.site (h.support A ha))).sub
      (h.individual hc (h.support A ha))).mul_left (q A))
  refine hg.congr_fun fun k => ?_
  rw [avg,mul_sum]
  exact sum_congr rfl fun _ _ => by rw [deltaOn]; ring

end SliceTest

end QXY.Cascade
