module

public import QXY.MomentWindow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Exact expectations of the first and second increments of the logarithm. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Cascade

open QXY.Mark QXY.Ray QXY.Polar

variable {I : Type} {S T A B : Finset I} {i j : I} {w f g e d : I → ℝ} {b : I → I → ℝ}
    {m l : ℕ} {x y z : ℝ}
variable {M u r p a v D R : ℝ} {q φ ψ : Finset I → ℝ} {F : Mark.Field I}
  {t : I → ℝ} {k : I}

theorem avg_outer (T : Finset I) (q : Finset I → ℝ) (B : Finset I)
    (f : I → Finset I → ℝ) :
    avg T.powerset q (fun A => ∑ j ∈ A ∪ B, f j A) =
      ∑ j ∈ T ∪ B, avg T.powerset q (fun A => seen (A ∪ B) j*f j A) := by
  unfold avg
  rw [sum_congr rfl (g:=fun A => q A * ∑ j ∈ T ∪ B, seen (A ∪ B) j*f j A) (fun A ha =>
    congrArg (q A * ·) (sum_restrict (union_subset_union (mem_powerset.mp ha) (Subset.refl B)) _))]
  simp only [mul_sum]
  rw [sum_comm]

theorem avg_one (T : Finset I) (q : Finset I → ℝ) (B : Finset I) (f : I → ℝ) :
    avg T.powerset q (fun A => ∑ j ∈ A ∪ B, f j) = ∑ j ∈ T ∪ B, oneAt T B q j*f j := by
  rw [avg_outer T q B (fun j _ => f j)]
  simp only [avg_right,oneAt]

theorem avg_two (T : Finset I) (q : Finset I → ℝ) (B : Finset I) (b : I → I → ℝ) :
    avg T.powerset q (fun A => ∑ j ∈ A ∪ B, ∑ k ∈ A ∪ B, b j k) =
      ∑ j ∈ T ∪ B, ∑ k ∈ T ∪ B, twoAt T B q j k*b j k := by
  rw [avg_outer T q B (fun j A => ∑ k ∈ A ∪ B, b j k)]
  refine sum_congr rfl fun j _ => ?_
  simp only [mul_sum]
  rw [avg_outer T q B (fun k A => seen (A ∪ B) j*b j k)]
  refine sum_congr rfl fun k _ => ?_
  rw [twoAt,← avg_right]
  exact avg_congr fun A _ => by ring

def linearPart (F : Mark.Field I) (i : I) (S : Finset I) (f : I → ℝ) :=
  ∑ j ∈ S, f j * (F.a i j + F.a j i)

def secondPart (F : Mark.Field I) (i : I) (S : Finset I) (f : I → ℝ) (b : I → I → ℝ) :=
  (∑ j ∈ S, ∑ k ∈ S, b j k * triple F i j k) + ∑ j ∈ S, f j * F.a j i^2

theorem linear_eval (hi : i ∉ T ∪ B) (F : Mark.Field I) (q : Finset I → ℝ) :
    avg T.powerset q (fun A => deltaOn (linearSum F) i (A ∪ B)) =
      linearPart F i (T ∪ B) (oneAt T B q) := by
  refine Eq.trans ?_ (avg_one T q B (fun j => F.a i j + F.a j i))
  refine avg_congr fun A ha => ?_
  unfold linearSum
  rw [jump_scatter F (mt (fun h => union_subset_union (mem_powerset.mp ha)
    (Subset.refl B) h) hi),sum_add_distrib]
  rfl

theorem second_eval (hi : i ∉ T ∪ B) (F : Mark.Field I) (q : Finset I → ℝ) :
    avg T.powerset q (fun A => deltaOn (quad F) i (A ∪ B)) =
      secondPart F i (T ∪ B) (oneAt T B q) (twoAt T B q) := by
  rw [secondPart,← avg_one,← avg_two,← avg_add]
  refine avg_congr fun A ha => ?_
  exact quad_step F (mt (fun h => union_subset_union (mem_powerset.mp ha) (Subset.refl B) h) hi)

end QXY.Cascade
