module

public import QXY.Plates
public import QXY.RollMoment
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Histories of the decreasing family of marked sites and their finite law. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Ray

abbrev History (n : ℕ) := ℕ → Finset (Site n)
abbrev Law (n : ℕ) := Mean (Finset (Site n))
variable {n j : ℕ}

def Nest (j : ℕ) (H : History n) :=
  ∀ i ≤ j, ∀ k ≤ i, H i ⊆ H k

def extend (H : History n) (j : ℕ) (F : Finset (Site n)) : History n :=
  fun i => if i ≤ j then H i else remain j (H j) F

theorem extend_old (H : History n) (F : Finset (Site n)) {i : ℕ} (hi : i ≤ j) :
    extend H j F i = H i := ite_eq_left hi

theorem extend_new (H : History n) (F : Finset (Site n)) :
    extend H j F (j+1) = remain j (H j) F := ite_eq_right (by omega)

theorem Nest.extend_next {H : History n} (h : Nest j H) (F : Finset (Site n)) :
    Nest (j+1) (extend H j F) := by
  intro i hi k hk
  by_cases h₁ : i ≤ j
  · rw [extend_old H F h₁,extend_old H F (hk.trans h₁)]
    exact h _ h₁ _ hk
  have hi' : i = j+1 := by omega
  subst i
  rcases hk.eq_or_lt with rfl|hk
  · exact Subset.rfl
  rw [extend_new,extend_old H F (by omega : k ≤ j)]
  exact (remain_sub ..).trans (h j le_rfl k (by omega))

def walk (A : Law n) : ℕ → Mean (History n)
  | 0 => A.map (fun X _ => X)
  | j+1 => (walk A j).bind (fun H => (roll (leaders j (H j)).toList).map (extend H j))

theorem walk_zero (A : Law n) (g : History n → ℝ) :
    walk A 0 g = A (fun X => g (fun _ => X)) := by rw [walk]; rfl

theorem walk_next (A : Law n) (j : ℕ) (g : History n → ℝ) :
    walk A (j+1) g = walk A j
      (fun H => roll (leaders j (H j)).toList (fun F => g (extend H j F))) := by
  rw [walk]; rfl

theorem walk_support (A : Law n) (j : ℕ) {f g : History n → ℝ}
    (h : ∀ H, Nest j H → f H ≤ g H) : walk A j f ≤ walk A j g := by
  induction j generalizing f g with
  | zero =>
    rw [walk_zero,walk_zero]
    exact A.mono fun X => h _ (fun _ _ _ _ => Subset.rfl)
  | succ j ih =>
    rw [walk_next,walk_next]
    exact ih fun H hH => (roll _).mono fun F => h _ (hH.extend_next F)

theorem walk_completion (A : Law n) (k j : ℕ) :
    walk A (j+k) (fun H => bit (H (j+k) = ∅)) =
    walk A j (fun H => completion n k j (H j)) := by
  induction k generalizing j with
  | zero =>
    rw [Nat.add_zero]
    exact (walk A j).congr fun H => by by_cases h : H j = ∅ <;> simp [completion,bit,h]
  | succ k ih =>
    rw [show j+(k+1)=j+1+k by omega,ih,walk_next]
    refine (walk A j).congr fun H => ?_
    simp only [extend_new]
    rw [completion]
    rfl

end QXY.Ray
