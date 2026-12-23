module

public import QXY.SubsetSign
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Controlling every monomial in a signed subset transform by deleting variables. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Mark

open QXY.Ray

variable {I : Type} {S : Finset I} {a b y M : ℝ} {h f g : Finset I → ℝ}

variable {u v : ℝ} {i : I}

theorem mass_empty (u : ℝ) (f : Finset I → ℝ) (S : Finset I) :
    mass S (select u f S) ∅ = invert u f S := by
  simp [mass,invert,bit]

theorem mass_absent (h : Finset I → ℝ) (hi : i ∉ S) (T : Finset I) :
    mass S h (insert i T) = 0 := by
  apply sum_eq_zero
  intro A ha
  have h' : ¬ insert i T ⊆ A :=
    fun k => hi (mem_powerset.mp ha (k (mem_insert_self ..)))
  rw [bit_false h',mul_zero]

theorem mass_step (u : ℝ) (f : Finset I → ℝ) (hi : i ∉ S) (T : Finset I) :
    mass (insert i S) (select (-u) f (insert i S)) (insert i T) =
    mass (insert i S) (select (-u) f (insert i S)) T + u * mass S (select (-u) f S) T := by
  simp only [mass,sum_powerset_insert hi,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro A ha
  have hA := mem_powerset.mp ha
  have he : i ∉ A := mt (@hA i) hi
  rw [insert_subset_iff,bit_false (show ¬ (i ∈ A ∧ T ⊆ A) from fun t => he t.1),
    insert_subset_iff, and_iff_right (mem_insert_self i A),select_skip _ f hi hA]
  ring

def Zp (u : ℝ) (f : Finset I → ℝ) := invert (-u) f

def GoodMoments (u y : ℝ) (f : Finset I → ℝ) (S : Finset I) :=
  Probe S y (select (-u) f S) (Zp u f S)

theorem probe_step (hu : 0 ≤ u) (hy : 1 ≤ y) (hp : 0 ≤ Zp u f S)
    (hr : ∀ T : Finset I, ∀ i ∉ T, insert i T = S →
      GoodMoments u y f T ∧ u*Zp u f T ≤ (y-1)*Zp u f S) :
    GoodMoments u y f S := by
  intro A
  induction A using Finset.induction_on with
  | empty =>
    rw [mass_empty,card_empty,pow_zero,mul_one]
    exact (abs_of_nonneg hp).le
  | @insert i A hi ih =>
    rw [card_insert_of_notMem hi,pow_succ]
    by_cases he : i ∈ S
    · let T := S.erase i
      have hn : i ∉ T := by simp [T]
      have hu' : insert i T = S := insert_erase he
      obtain ⟨hm,hb⟩ := hr T i hn hu'
      have hg := mass_step u f hn A
      rw [hu'] at hg
      rw [hg]
      refine (abs_add_le ..).trans ((add_le_add (d := (y-1)*Zp u f S*y^A.card) ih ?_).trans ?_)
      · rw [abs_mul,abs_of_nonneg hu]
        exact (mul_le_mul_of_nonneg_left (hm A) hu).trans
          ((mul_assoc _ _ _).symm.le.trans (mul_le_mul_of_nonneg_right hb
            (pow_nonneg (zero_le_one.trans hy) _)))
      exact le_of_eq (by ring)
    rw [mass_absent _ he,abs_zero]
    exact mul_nonneg hp (mul_nonneg (pow_nonneg (zero_le_one.trans hy) _) (zero_le_one.trans hy))

end QXY.Mark
