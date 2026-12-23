module

public import QXY.MomentCurve
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Bounding a signed increment of each homogeneous degree by the mean value theorem. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Cascade

open QXY.Mark QXY.Ray QXY.Polar

variable {I : Type} {S T A B : Finset I} {i j : I} {w f g e d : I → ℝ} {b : I → I → ℝ}
    {m l : ℕ} {x y z : ℝ}

variable {J : Type} {U : Finset J} {q : J → ℝ} {X : J → I → ℝ} {M : ℝ}
variable {F : Mark.Field I} {t : I → ℝ}

def swept (U : Finset J) (q : J → ℝ) (X : J → I → ℝ) (S : Finset I) (b : I → I → ℝ)
    (i : I) (m : ℕ) (v : ℝ) :=
  avg U q fun A => homogeneous S b (clockLine (X A) i v) m

theorem sweep_slope (hi : i ∈ S) (hx : ∀ A ∈ U, X A i = 1) (q : J → ℝ)
    (b : I → I → ℝ) (m : ℕ) (v : ℝ) :
    HasDerivAt (swept U q X S b i m) (avg U q
      (fun A => rawSlope S b (clockLine (X A) i v) i m)) v :=
  HasDerivAt.fun_sum (A:=fun A r => q A * homogeneous S b (clockLine (X A) i r) m)
    (A':=fun A => q A * rawSlope S b (clockLine (X A) i v) i m)
    fun A ha => (power_slope hi (hx A ha) b v m).const_mul _

theorem MomentTest.sweep (h : MomentTest U q X S w M) (hp : Pattern S b e)
    (hi : i ∈ S) (hx : ∀ A ∈ U, X A i = 1)
    (hw : ∀ i, 0 < w i) (hm : 2 ≤ m) (hM : 0 ≤ M) :
    |swept U q X S b i m 1 - swept U q X S b i m 0| ≤
      (∑ j ∈ S, w j)^(m+1) * (M*tariff (m+1)) := by
  let H := swept U q X S b i m
  let G (v) := avg U q fun A => rawSlope S b (clockLine (X A) i v) i m
  have hd (v : ℝ) : HasDerivAt H (G v) v := sweep_slope hi hx q b m v
  obtain ⟨v,hv,he⟩ := exists_hasDerivAt_eq_slope H G zero_lt_one
    (fun v _ => (hd v).continuousAt.continuousWithinAt) (fun v _ => hd v)
  rw [sub_zero,div_one] at he
  change |H 1 - H 0| ≤ _
  rw [← he]
  have ha := h.scale (f:=ramp i v) (by
    intro j; rw [ramp]; split
    · exact ⟨hv.1.le,hv.2.le⟩
    exact ⟨zero_le_one,le_rfl⟩)
  exact ha.raw hp hi hw hm hM

end QXY.Cascade
