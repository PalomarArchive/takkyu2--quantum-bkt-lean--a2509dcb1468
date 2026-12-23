module

public import QXY.MeanIncrement
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Identify the endpoints of the row polynomial with the two event sets. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Cascade

open QXY.Mark QXY.Ray QXY.Polar

variable {I : Type} {S T A B : Finset I} {i j : I} {w f g e d : I → ℝ} {b : I → I → ℝ}
    {m l : ℕ} {x y z : ℝ}

variable {J : Type} {U : Finset J} {q : J → ℝ} {X : J → I → ℝ} {M : ℝ}
variable {F : Mark.Field I} {t : I → ℝ}
variable {Y : J → Finset I}

def seen (A : Finset I) (j : I) := bit (j ∈ A)
def basicMatrix (F : Mark.Field I) (i j : I) := F.a i j / F.h
def degree (F : Mark.Field I) (m : ℕ) (A : Finset I) := ∑ j ∈ A, swing F j A ^ (m+1)

theorem sweep_one (i : I) (A : Finset I) : clockLine (seen A) i 1 = seen A := by
  funext j; simp [clockLine,ramp]

theorem sweep_zero (ha : i ∉ A) : clockLine (seen (insert i A)) i 0 = seen A := by
  funext j
  by_cases he : j = i
  · subst j; simp [clockLine,ramp,seen,ha,bit]
  simp [clockLine,ramp,seen,he]

theorem row_seen (hp : 0 < F.h) (ha : A ⊆ S) (i : I) :
    F.h * rowVal S (basicMatrix F) (seen A) i = swing F i A := by
  rw [rowVal,swing,sum_restrict ha,avg,mul_sum]
  refine sum_congr rfl fun j _ => ?_
  unfold basicMatrix seen
  field_simp

theorem power_seen (hp : 0 < F.h) (ha : A ⊆ S) (m : ℕ) :
    F.h^(m+1)*homogeneous S (basicMatrix F) (seen A) m = degree F m A := by
  rw [homogeneous,degree,sum_restrict ha,avg,mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [← row_seen hp ha,mul_pow,mul_left_comm]
  rfl

theorem power_delta (hp : 0 < F.h) (hi : i ∈ S) (ht : ∀ A ∈ U, Y A ⊆ S)
    (hx : ∀ A ∈ U, i ∉ Y A) (q : J → ℝ) (m : ℕ) :
    avg U q (fun A => deltaOn (degree F m) i (Y A)) =
      F.h^(m+1)*(swept U q (fun A => seen (insert i (Y A))) S (basicMatrix F) i m 1 -
        swept U q (fun A => seen (insert i (Y A))) S (basicMatrix F) i m 0) := by
  rw [swept,swept,← avg_sub,← avg_mul]
  refine avg_congr fun A ha => ?_
  rw [deltaOn,sweep_one,sweep_zero (hx A ha),mul_sub,
    power_seen hp (insert_subset hi (ht A ha)),power_seen hp (ht A ha)]

end QXY.Cascade
