module

public import QXY.CascadeLink
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! For one extra active letter, compare deletion and retention against the two prescribed factors. -/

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


structure NextBound (F : Mark.Field I) (u C W G r a R P p : ℝ) : Prop where
  positive : 0 < u
  center : |F.c| ≤ a
  width : 0 ≤ R
  cap : a+R < 1
  step : 2*riseRate a*F.h ≤ C
  range : F.h * W ≤ R
  grow : G ≤ P
  floor : 1 ≤ p
  small : p ≤ r
  main : u * exp (errorBase a R) ≤ P * exp (logAmp F.c)
  other : (p-1)*exp (logAmp F.c + errorTop a R) ≤ p*u

def lowerFee (F : Mark.Field I) (a R C : ℝ) (S : Finset I) (e w : I → ℝ) (i : I) :=
  logAmp F.c-errorBase a R-C*(∑ j ∈ opposite S e i, w j)

namespace NextBound
variable (h : NextBound F u C W G r a R P p)
include h

theorem unit : 0 ≤ C := by
  have ha : a < 1 := by linarith [h.width,h.cap]
  exact le_trans (mul_nonneg
    (mul_nonneg (by norm_num) ((abs_nonneg _).trans (rise_abs h.center ha))) F.nn) h.step

theorem pay (hw : Supply S T e P C w) (hi : i ∈ T) :
    w i*u ≤ (w i-1)*exp (lowerFee F a R C S e w i) := by
  let Y := C*(∑ j ∈ opposite S e i, w j)
  have hg := hw.pays i hi
  change w i * (P * exp Y) ≤ w i-1 at hg
  rw [lowerFee,exp_sub,exp_sub,← mul_div_assoc,le_div_iff₀ (exp_pos _),← mul_div_assoc,le_div_iff₀ (exp_pos _)]
  linarith only [mul_le_mul_of_nonneg_right hg (exp_pos (logAmp F.c)).le,
    mul_le_mul_of_nonneg_left h.main (mul_nonneg (zero_le_one.trans (hw.one i)) (exp_pos Y).le)]

theorem insert_lower (hw : Supply S T e P C w) (hi : i ∈ T) :
    u < exp (lowerFee F a R C S e w i) := by
  apply lt_of_mul_lt_mul_left _ (zero_le_one.trans (hw.one i))
  linarith only [h.pay hw hi,exp_pos (lowerFee F a R C S e w i)]

theorem vary (ht : Chronology F S t e) (hs : T ⊆ S)
    (ha : insert i A ⊆ T) (hi : i ∉ A) (hφ : OnFace F S T φ)
    (hm : Reads A q f r 1) (hf : ∀ j, 1 ≤ f j) (hw : f ≤ w) (hW : (∑ j ∈ S, f j) ≤ W)
    (hr : r ≤ 2) :
    lowerFee F a R C S e w i ≤ avg A.powerset q (deltaOn φ i) ∧
      avg A.powerset q (deltaOn φ i) ≤ logAmp F.c + errorTop a R := by
  obtain ⟨h₁,h₂⟩ := hφ.varying (zero_le_one.trans (h.floor.trans h.small)) hr ht hm hf hs ha hi
    ((mul_le_mul_of_nonneg_left hW F.nn).trans h.range) h.center h.cap
  exact ⟨le_trans (sub_le_sub_left (mul_le_mul h.step
    (sum_le_sum fun j _ => hw j) (sum_nonneg fun j _ => zero_le_one.trans (hf j)) h.unit) _) h₁,h₂⟩

end NextBound

end QXY.Cascade
