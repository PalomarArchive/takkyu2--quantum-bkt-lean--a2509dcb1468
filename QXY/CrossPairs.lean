module

public import QXY.DegreeStep
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A pivot partitions the remaining letters by the sign of its interaction. -/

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


def leftOf (F : Mark.Field I) (i j : I) := F.a i j < 0

def unlike (e : I → ℝ) (i j : I) := e j ≠ e i

theorem pair_sign (h : Chronology F S t e) (hi : i ∈ S) (hj : j ∈ S) (he : j ≠ i) :
    (F.a i j = F.h ∨ F.a i j = -F.h) ∧ F.a j i = -(F.a i j)*e i*e j := by
  rcases lt_or_gt_of_ne (fun ht => he (h.ht hj hi ht) : t j ≠ t i) with ht|ht
  · rw [(h.early _ hi _ hj ht).1,(h.early _ hi _ hj ht).2]
    rcases h.signs.all _ hj with h|h <;> simp [h]
  rw [(h.early _ hj _ hi ht).1,(h.early _ hj _ hi ht).2]
  rcases h.signs.all _ hj with h|h <;> simp [h]

theorem cross_eq (h : Chronology F S t e) (hi : i ∈ S) (hj : j ∈ S) (hk : k ∈ S)
    (he : j ≠ i) (hf : k ≠ i) (hl : leftOf F i j ↔ leftOf F i k) :
    triple F i j k = F.h^2 := by
  obtain ⟨h₁,h₂⟩ := pair_sign h hi hj he
  obtain ⟨h₃,h₄⟩ := pair_sign h hi hk hf
  have hp := h.hp
  have ha : F.a i j = F.a i k := by
    unfold leftOf at hl
    rcases h₁ with hz|hz <;> rcases h₃ with hw|hw <;> rw [hz,hw] at hl ⊢ <;>
      simp [hp,not_lt_of_ge hp.le] at hl
  by_cases hg : j = k
  · subst k
    rw [triple,F.zero,mul_zero,add_zero,add_zero]
    rcases h₁ with h'|h' <;> rw [h'] <;> ring
  obtain ⟨_,h₅⟩ := pair_sign h hj hk (Ne.symm hg)
  rw [triple,h₂,h₄,h₅,← ha]
  have hh := (unit_clock h).unit _ hk
  rcases h₁ with h'|h' <;> rw [h'] <;>
    linarith only [congrArg (fun z => F.h*e i*F.a j k*e j*z) hh]

theorem parallel_sorted (h : Chronology F S t e)
    (hi : i ∈ S) (hj : j ∈ S) (hk : k ∈ S)
    (h₁ : t i < t j) (h₂ : t j < t k) (he : e j = e i) (hf : e k = e i) :
    triple F i j k = F.h^2 := by
  apply cross_eq h hi hj hk (fun hz => h₁.ne (congrArg t hz.symm))
    (fun hz => (h₁.trans h₂).ne (congrArg t hz.symm))
  rw [leftOf,leftOf,(h.early _ hj _ hi h₁).2,(h.early _ hk _ hi (h₁.trans h₂)).2,he,hf]

theorem parallel_cross (h : Chronology F S t e)
    (hi : i ∈ S) (hj : j ∈ S) (hk : k ∈ S)
    (h₁ : j ≠ i) (h₂ : k ≠ i) (he : e j = e i) (hf : e k = e i) :
    triple F i j k = F.h^2 := by
  have hp : t j ≠ t i := fun ht => h₁ (h.ht hj hi ht)
  have hq : t k ≠ t i := fun ht => h₂ (h.ht hk hi ht)
  rcases lt_or_gt_of_ne hp with ha|ha <;> rcases lt_or_gt_of_ne hq with hb|hb
  · apply cross_eq h hi hj hk h₁ h₂
    rw [leftOf,leftOf,(h.early _ hi _ hj ha).1,(h.early _ hi _ hk hb).1,he,hf]
  · rw [triple_swap]
    exact parallel_sorted h hj hi hk ha hb he.symm (hf.trans he.symm)
  · rw [triple_end,triple_swap]
    exact parallel_sorted h hk hi hj hb ha hf.symm (he.trans hf.symm)
  apply cross_eq h hi hj hk h₁ h₂
  rw [leftOf,leftOf,(h.early _ hj _ hi ha).2,(h.early _ hk _ hi hb).2,he,hf]

end QXY.Cascade
