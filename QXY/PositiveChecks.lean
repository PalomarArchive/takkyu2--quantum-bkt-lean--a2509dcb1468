module

public import QXY.RatioChecks
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Soundness of upper bounds, strict comparisons and rounding to a common mesh. -/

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

theorem Above.mul (hx : X.Above x) (hy : Y.Above y) : (X*Y).Above (x*y) := by
  intro ho
  obtain ⟨ha,hb⟩ := factors (show 0 < X.den*Y.den from ho)
  rw [(X.exact_val.mul Y.exact_val) ho]
  exact ⟨mul_nonneg (hx ha).1 (hy hb).1,mul_le_mul (hx ha).2 (hy hb).2 (hy hb).1 X.nn⟩

theorem Above.sqr (hx : X.Above x) : X.sqr.Above (x^2) := by rw [sq]; exact hx.mul hx

theorem Above.le (hx : X.Above x) (hy : Y.Is y) (h : X.below Y = true) : x ≤ y := by
  simp only [below,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨ha,hb⟩,hc⟩ := h
  rw [← hy hb]
  refine le_trans (hx ha).2 ?_
  rw [value,value,div_le_div_iff₀ (by positivity) (by positivity)]
  exact_mod_cast hc

theorem Above.lt (hx : X.Above x) (hy : Y.Is y) (h : X.smaller Y = true) : x < y := by
  simp only [smaller,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨ha,hb⟩,hc⟩ := h
  rw [← hy hb]
  refine lt_of_le_of_lt (hx ha).2 ?_
  rw [value,value,div_lt_div_iff₀ (by positivity) (by positivity)]
  exact_mod_cast hc

theorem Is.le (hx : X.Is x) (hy : Y.Is y) (h : X.below Y = true) : x ≤ y :=
  hx.above.le hy h

theorem Is.lt (hx : X.Is x) (hy : Y.Is y) (h : X.smaller Y = true) : x < y :=
  hx.above.lt hy h

def up (X : RQ) (k : ℕ) := X.num*k/X.den+1

theorem up_bound (X : RQ) (k : ℕ) (hk : 0 < k) (h : X.Ok) :
    X.value ≤ X.up k / (k:ℝ) := by
  have hp : 0 < X.den := h
  have hv : X.num*k ≤ X.up k * X.den := by
    unfold up
    exact (Nat.lt_mul_div_succ (X.num*k) hp).le.trans_eq (mul_comm _ _)
  rw [value,div_le_div_iff₀ (by positivity) (by positivity)]
  exact_mod_cast hv

theorem one : (nat 1).Is 1 := by simpa using whole 1
theorem two : (nat 2).Is 2 := by simpa using whole 2
theorem three : (nat 3).Is 3 := by simpa using whole 3
theorem four : (nat 4).Is 4 := by simpa using whole 4

end RQ

end QXY.Cascade
