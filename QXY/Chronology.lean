module

public import QXY.PairedRise
public import QXY.JumpCost
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Oriented, strictly time-ordered fields and the two reversals used at a deleted event. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Polar

open QXY.Mark QXY.Ray

variable {I : Type} {S T : Finset I} {u h x y : ℝ} {i j : I} {t w e : I → ℝ}

variable {F : Mark.Field I} {r : ℝ}

structure Chronology (F : Mark.Field I) (S : Finset I) (t e : I → ℝ) : Prop where
  hp : 0 < F.h
  signs : Signs e S
  ht : Set.InjOn t S
  early : ∀ i ∈ S, ∀ j ∈ S, t j < t i →
    F.a i j = F.h*e j ∧ F.a j i = -F.h*e i

def negative (F : Mark.Field I) : Mark.Field I where
  c := -F.c
  h := F.h
  a i j := -(F.a i j)
  zero i := by rw [F.zero,neg_zero]
  abs i j := by rw [abs_neg]; exact F.abs i j
  nn := F.nn

theorem negative_weight (F : Mark.Field I) (S : Finset I) : (negative F).weight S = F.weight S := by
  unfold Mark.Field.weight
  refine prod_congr rfl fun i _ => ?_
  simp only [Mark.Field.atHop,negative,sum_neg_distrib,← neg_add,neg_sq]

theorem Chronology.rewind (a : Chronology F S t e) : Chronology F S (-t) (-e) := by
  refine ⟨a.hp,⟨fun i hi => ?_⟩,fun _ hx _ hy h => a.ht hx hy (neg_inj.mp h),?_⟩
  · rcases a.signs.all i hi with h|h <;> simp [h]
  intro i hi j hj ht
  obtain ⟨h₁,h₂⟩ := a.early j hj i hi (neg_lt_neg_iff.mp ht)
  rw [h₁,h₂,Pi.neg_apply,Pi.neg_apply]
  constructor <;> ring

theorem Chronology.turn (a : Chronology F S t e) : Chronology (negative F) S (-t) e := by
  refine ⟨a.hp,a.signs,fun _ hx _ hy h => a.ht hx hy (neg_inj.mp h),?_⟩
  intro i hi j hj ht
  obtain ⟨h₁,h₂⟩ := a.early j hj i hi (neg_lt_neg_iff.mp ht)
  change -F.a i j = _ ∧ -F.a j i = _
  rw [h₁,h₂]
  simp [negative]

theorem prior_next (ht : Set.InjOn t S) (hi : i ∈ S) :
    prior t S i ∪ nextSet t S i = S.erase i := by
  ext j
  rw [mem_union,prior,nextSet,mem_filter,mem_filter,mem_erase]
  constructor
  · rintro (⟨hj,he⟩|⟨hj,he⟩)
    · exact ⟨fun h => he.ne (congrArg t h),hj⟩
    exact ⟨fun h => he.ne (congrArg t h.symm),hj⟩
  rintro ⟨hn,hj⟩
  exact (lt_or_gt_of_ne fun he => hn (ht hj hi he)).imp (And.intro hj) (And.intro hj)

theorem sum_earlier (f : I → ℝ) (ht : Set.InjOn t S) (hi : i ∈ S) :
    ∑ j ∈ S.erase i, f j = ∑ j ∈ prior t S i, f j + ∑ j ∈ nextSet t S i, f j := by
  rw [← prior_next ht hi,sum_union]
  exact disjoint_left.mpr fun _ ha hb => ((mem_filter.mp ha).2).not_gt (mem_filter.mp hb).2

theorem Chronology.segment (a : Chronology F S t e) (hc : 0 ≤ F.c)
    (hx : F.c+F.h*S.card < 1) :
    Segment S (F.c-F.h*totalSign e S) F.h t e (fun i => F.atHop i S) := by
  refine ⟨a.hp.le,a.ht,a.signs,?_,?_,?_⟩
  · intro i hi
    have h₁ : (∑ j ∈ prior t S i, F.a i j) = F.h*totalSign e (prior t S i) := by
      rw [totalSign,mul_sum]
      exact sum_congr rfl fun j hj => (a.early i hi j (mem_filter.mp hj).1 (mem_filter.mp hj).2).1
    have h₂ : (∑ j ∈ nextSet t S i, F.a i j) = -F.h*totalSign e (nextSet t S i) := by
      rw [totalSign,mul_sum]
      exact sum_congr rfl fun j hj => (a.early j (mem_filter.mp hj).1 i hi (mem_filter.mp hj).2).2
    rw [Mark.Field.atHop,← add_sum_erase _ _ hi,F.zero,sum_earlier _ a.ht hi,
      h₁,h₂,sign_parts a.ht hi]
    ring
  · unfold fall
    linarith
  unfold rise
  linarith

end QXY.Polar
