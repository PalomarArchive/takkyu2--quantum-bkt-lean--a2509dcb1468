module

public import QXY.CompleteRange
public import QXY.FairShare
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Turn a degree table into a bounded payment depending only on the marked times. -/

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


def lightRatio : ℝ := 50/59
theorem light_pos : 0 < lightRatio := by norm_num [lightRatio]
theorem light_le : lightRatio ≤ 1 := by norm_num [lightRatio]

def paidPiece (F : Mark.Field I) (A : Finset I) :=
  R₀.retained R₀.long A.card * Zp (59/100) F.weight A

def note (F : Mark.Field I) (A : Finset I) :=
  (100/59:ℝ)^A.card * max 0 (R₀.paidPiece F A)

def pool (F : Mark.Field I) (S : Finset I) := fair S (R₀.note F)
def due (F : Mark.Field I) (S : Finset I) := lightRatio^S.card * F.weight S

theorem note_nn (F : Mark.Field I) (A : Finset I) : 0 ≤ R₀.note F A :=
  mul_nonneg (by positivity) (le_max_left ..)

theorem pool_nn (F : Mark.Field I) (S : Finset I) : 0 ≤ R₀.pool F S :=
  mul_nonneg (by positivity) (sum_nonneg fun _ _ => R₀.note_nn ..)

theorem due_nn (F : Mark.Field I) (S : Finset I) : 0 ≤ due F S :=
  mul_nonneg (pow_nonneg light_pos.le _) (prod_nonneg fun _ _ => sqrt_nonneg _)

theorem weight_le (F : Mark.Field I) (S : Finset I) : F.weight S ≤ 1 :=
  prod_le_one₀ (fun _ _ => sqrt_nonneg _) fun i _ =>
    sqrt_le_iff.mpr ⟨zero_le_one,by nlinarith [sq_nonneg (F.atHop i S)]⟩

theorem due_le (F : Mark.Field I) (S : Finset I) : due F S ≤ 1 :=
  (mul_le_of_le_one_right (pow_nonneg light_pos.le _) (weight_le ..)).trans
    (pow_le_one₀ light_pos.le light_le)

theorem piece_cost (F : Mark.Field I) (A : Finset I) :
    Zp (59/100) F.weight A ≤ (2:ℝ)^A.card := by
  have hh (B : Finset I) : Mark.select (-(59/100)) F.weight A B ≤ 1 := by
    refine (mul_le_of_le_one_left (show 0 ≤ F.weight B from
      prod_nonneg fun _ _ => sqrt_nonneg _) ?_).trans (weight_le ..)
    refine (le_abs_self _).trans ?_
    rw [abs_pow]
    exact pow_le_one₀ (abs_nonneg _) (by norm_num)
  refine le_trans (sum_le_sum (s:=A.powerset) fun B _ => hh B) ?_
  simp [card_powerset]

end Book

end QXY.Cascade
