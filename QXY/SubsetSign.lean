module

public import QXY.ExpenseSeries
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The subset transform and its exact inverse at any real fugacity. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Mark

open QXY.Ray

variable {I : Type} {S : Finset I} {a b y M : ℝ} {h f g : Finset I → ℝ}

variable {u v : ℝ} {i : I}

def select (u : ℝ) (f : Finset I → ℝ) (S : Finset I) (A : Finset I) :=
  u^(S.card-A.card)*f A

def invert (u : ℝ) (f : Finset I → ℝ) (S : Finset I) :=
  ∑ A ∈ S.powerset, select u f S A

@[simp] theorem invert_empty (u : ℝ) (f : Finset I → ℝ) : invert u f ∅ = f ∅ := by
  simp [invert,select]

theorem select_skip (u : ℝ) (f : Finset I → ℝ) (hi : i ∉ S) {A : Finset I} (ha : A ⊆ S) :
    select u f (insert i S) A = u * select u f S A := by
  have := card_le_card ha
  rw [select,select,card_insert_of_notMem hi,show S.card+1-A.card = S.card-A.card+1 by omega,
    pow_succ',mul_assoc]

theorem select_insert (u : ℝ) (f : Finset I → ℝ) (hi : i ∉ S) {A : Finset I} (ha : A ⊆ S) :
    select u f (insert i S) (insert i A) = select u (fun B => f (insert i B)) S A := by
  rw [select,select,card_insert_of_notMem hi,card_insert_of_notMem (mt (@ha i) hi),
    Nat.add_sub_add_right]

theorem invert_insert (u : ℝ) (f : Finset I → ℝ) (hi : i ∉ S) :
    invert u f (insert i S) = u * invert u f S + invert u (fun B => f (insert i B)) S := by
  rw [invert,sum_powerset_insert hi,invert,invert,mul_sum]
  exact congrArg₂ (· + ·) (sum_congr rfl fun A ha => select_skip u f hi (mem_powerset.mp ha))
    (sum_congr rfl fun A ha => select_insert u f hi (mem_powerset.mp ha))

theorem invert_congr (u : ℝ) (he : ∀ A ⊆ S, f A = g A) :
    invert u f S = invert u g S :=
  sum_congr rfl fun A ha => by rw [select,select,he _ (mem_powerset.mp ha)]

theorem invert_lin (u v : ℝ) (f g : Finset I → ℝ) (S : Finset I) :
    invert u (fun B => v * f B+g B) S = v * invert u f S + invert u g S := by
  simp only [invert,mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun A _ => by unfold select; ring

theorem invert_twice (u : ℝ) (f : Finset I → ℝ) (S : Finset I) :
    invert u (invert (-u) f) S = f S := by
  induction S using Finset.induction_on generalizing f with
  | empty => simp
  | @insert i S hi ih =>
    rw [invert_insert _ _ hi,ih,invert_congr (g := fun A => (-u)*invert (-u) f A +
      invert (-u) (fun B => f (insert i B)) A) _ (fun A ha =>
        invert_insert _ _ (mt (@ha i) hi)),invert_lin,ih,ih]
    ring

end QXY.Mark
