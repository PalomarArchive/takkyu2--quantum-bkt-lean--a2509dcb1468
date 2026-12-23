module

public import QXY.UniformShare
public import QXY.Envelope
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Completion of the square gives a positive two-width pixel with the prescribed moments. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Pulse

open QXY.Ray QXY.Rough
namespace Sheet
variable (L : Sheet)

abbrev Labels := Index L.strong ⊕ Index L.weak

def width : L.Labels → ℝ := Sum.elim (fun _ => L.wide) (fun _ => L.slim)
def location : L.Labels → ℝ :=
  Sum.elim (fun i => slope L.strong i / (2*L.wide)) (fun i => slope L.weak i / (2*L.slim))
def baseWt : L.Labels → ℝ :=
  Sum.elim (fun i => coeff (L.strong.get i.1)) (fun i => coeff (L.weak.get i.1))

variable (H : L.Correct) (hf : Live L.strong)
def mixture : Pixel L.Labels where
  δ := L.width
  v := L.location
  a i := L.baseWt i * Real.exp (L.width i * (L.location i)^2)
  nn i := by cases i <;> exact mul_nonneg (coeff_nn _) (Real.exp_pos _).le
  nz := by
    have ha : ∃ i : Index L.strong, 0 < coeff (L.strong.get i.1) := by
      by_contra! hn
      apply (hf 0).not_ge
      exact sum_nonpos fun i _ => mul_nonpos_of_nonpos_of_nonneg (hn i) (Real.exp_pos _).le
    obtain ⟨i,hi⟩ := ha
    exact ⟨.inl i,mul_pos hi (Real.exp_pos _)⟩
  pos i := by
    cases i
    · exact L.wide_pos H
    exact L.slim_pos H

theorem complete {s : ℝ} (h : 0 < s) (a t x : ℝ) :
    a * Real.exp (s * (t/(2*s))^2) * Real.exp (-s*(x-t/(2*s))^2) =
      a * Real.exp (t*x) * Real.exp (-s*x^2) := by
  rw [mul_assoc,mul_assoc,← Real.exp_add,← Real.exp_add]
  congr 2
  field_simp
  ring

theorem weight (x : ℝ) : (L.mixture H hf).weight x = L.curve x := by
  rw [Pixel.weight,Fintype.sum_sum_type,curve,primary,secondary,bellSum,bellSum,rays,rays,sum_mul,sum_mul]
  apply congrArg₂ (· + ·)
  · exact sum_congr rfl fun _ _ => complete (L.wide_pos H) _ _ _
  exact sum_congr rfl fun _ _ => complete (L.slim_pos H) _ _ _

theorem moment (x h : ℝ) : (L.mixture H hf).moment x h =
    Real.exp (h^2*L.wide)*L.primary x + Real.exp (h^2*L.slim)*L.secondary x := by
  rw [Pixel.moment,Fintype.sum_sum_type,primary,secondary,bellSum,bellSum,rays,rays,sum_mul,sum_mul,mul_sum,mul_sum]
  apply congrArg₂ (· + ·)
  · exact sum_congr rfl fun _ _ => congrArg (_ * ·) (complete (L.wide_pos H) _ _ _)
  exact sum_congr rfl fun _ _ => congrArg (_ * ·) (complete (L.slim_pos H) _ _ _)

theorem bounded {D : ℝ} (hs : L.wide ≤ D) (hw : L.slim ≤ D) :
    (L.mixture H hf).Bounded D := by
  rintro (i|i)
  · exact hs
  exact hw

end Sheet

end QXY.Pulse
