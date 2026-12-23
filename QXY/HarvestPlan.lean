module

public import QXY.HarvestDown
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Connect the order argument to a finite transition band and the two endpoint deletion checks. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Polar

open QXY.Mark

variable {I : Type} {S V A B T : Finset I} {i : I} {u p : ℝ} {f : Finset I → ℝ}
  {v w : ℕ → ℝ} {j N K H D : ℕ}


structure HarvestPlan (N K D : ℕ) where
  roll : RollPlan N
  upper : ℕ → ℕ → ℝ
  allowance : ℕ → ℝ
  base : ∀ j, upper N j ≤ roll.credit 0 j
  final : ∀ k, N ≤ k → k ≤ D → ∀ j, upper D j ≤ upper k j
  step : ∀ k, N < k → k ≤ D → ∀ j ≤ K, allowance k * upper k j ≤ (k-(j:ℝ))*upper (k-1) j
  bound : ∀ k, N ≤ k → k ≤ D → EndsAt K (upper k)
  pos : ∀ k, N < k → k ≤ D → 0 < allowance k
  fit : N ≤ D
  valid : ∀ j, K < j → roll.credit 0 j = 0

theorem RollPlan.Suitable.sub {P : RollPlan N} (h : P.Suitable u f S) (hv : T ⊆ S) :
    P.Suitable u f T := fun A B hs => h A B (hs.trans hv)

namespace HarvestPlan

variable (R : HarvestPlan N K D)

structure Prepared (R : HarvestPlan N K D) (u : ℝ) (f : Finset I → ℝ) (S : Finset I) : Prop where
  nn : 0 ≤ u
  pos : ∀ A, 0 ≤ f A
  faces : R.roll.Suitable u f S
  small : ∀ A ⊆ S, A.card ≤ K → 0 ≤ Zp u f A
  delete : ∀ A ⊆ S, N < A.card → A.card ≤ D →
      u * ∑ i ∈ A, f (A.erase i) ≤ R.allowance A.card * f A

theorem short (h : R.Prepared u f S) (ht : T ⊆ S) (hs : T.card ≤ N) :
    harvest u f (R.upper N) T ≤ f T := by
  refine le_trans ?_ (R.roll.harvest_le (h.faces.sub ht) hs h.nn h.pos)
  refine harvest_mono h.nn (fun A ha he => ⟨R.base _,h.small A (ha.trans ht) ?_⟩)
  by_contra! hx
  exact he (((R.bound _ le_rfl R.fit _).2 hx).trans (R.valid _ hx).symm)

theorem grow (h : R.Prepared u f S) (ht : T ⊆ S) (hn : N ≤ T.card) (hs : T.card ≤ D) :
    harvest u f (R.upper T.card) T ≤ f T := by
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    rcases hn.eq_or_lt with he|he
    · rw [← he]
      exact R.short h ht he.ge
    refine harvest_step h.nn (R.pos _ he hs) (R.bound _ hn hs)
      (R.bound (T.card-1) (by omega) (by omega)) (fun _ ha => h.small _ (ha.trans ht))
      (R.step _ he hs) (h.delete _ ht he hs) fun i hi => ?_
    rw [← card_erase_of_mem hi]
    have hv := card_erase_add_one hi
    exact ih _ (erase_ssubset hi) ((erase_subset ..).trans ht) (by omega) (by omega)

theorem upper_bound (h : R.Prepared u f S) (hs : S.card ≤ D) :
    harvest u f (R.upper D) S ≤ f S := by
  let k := max N S.card
  have hk : N ≤ k := le_max_left ..
  have hl : k ≤ D := max_le R.fit hs
  have he : harvest u f (R.upper k) S ≤ f S := by
    rcases le_total S.card N with ht|ht
    · rw [show k=N from max_eq_left ht]
      exact R.short h (Subset.refl S) ht
    rw [show k=S.card from max_eq_right ht]
    exact R.grow h (Subset.refl S) ht hs
  refine le_trans (harvest_mono h.nn fun A ha hn => ⟨R.final _ hk hl _,h.small _ ha ?_⟩) he
  by_contra! ht
  exact hn (((R.bound _ R.fit le_rfl _).2 ht).trans ((R.bound _ hk hl _).2 ht).symm)

end HarvestPlan

end QXY.Polar
