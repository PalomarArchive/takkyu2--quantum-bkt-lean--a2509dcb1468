module

public import QXY.FarFloor
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Clear the factorial and rank denominators once at the junction. -/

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
variable {panel : Panel} {b₀ j₀ n₀ l₀ : ℕ}
namespace Book
variable {B₀ : Book} (R₀ : Book)


def Entry (k : ℕ) :=
  k.descFactorial R₀.depth * 59^(k-125) * (10^126*1000^240*10^(k-240))
    ≤ 27^126*capital*3^(k-240) * (100^(k-125)*(125:ℕ).descFactorial R₀.depth)

structure Trusted (R₀ : Book) : Prop extends R₀.Certified where
  extra : R₀.Extension
  large : 140 ≤ R₀.long
  test : R₀.Entry (R₀.long+100)

def middle (k : ℕ) := (capital:ℝ)/1000^240*(3/10:ℝ)^(k-240)

theorem entry {k : ℕ} (hc : R₀.Certified) (h : R₀.Entry k) :
    R₀.bound k ≤ (27/10:ℝ)^126 * middle k := by
  have hp : (0:ℝ) < (125:ℕ).descFactorial R₀.depth := by
    have := hc.size
    exact_mod_cast Nat.descFactorial_pos.mpr (show R₀.depth ≤ 125 by omega)
  rw [bound,middle,← mul_assoc ((27/10:ℝ)^126),
    div_pow,← mul_div_assoc,div_div,div_pow,div_pow,div_mul_div_comm,div_mul_div_comm,
    div_le_div_iff₀ (by positivity) (by positivity)]
  unfold Entry at h
  exact_mod_cast h

theorem at_junction (hc : R₀.Trusted) :
    R₀.bound (R₀.long+100) ≤ R₀.markup (R₀.long+100) * middle (R₀.long+100) := by
  apply (R₀.entry hc.toCertified hc.test).trans
  have hx : R₀.markup (R₀.long+100) = (exp 1)^126 := by
    rw [markup,Nat.add_sub_cancel_left,← exp_nat_mul]
    congr 1; norm_num [bill]
  rw [hx]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by norm_num) (by linarith [exp_one_gt_d9]) _) (by unfold middle; positivity)

end Book

end QXY.Cascade
