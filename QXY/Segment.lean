module

public import QXY.AmpPair
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A deterministic path segment, encoded by its signs, times and midpoint values. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Polar

open QXY.Mark QXY.Ray

variable {I : Type} {S T : Finset I} {u h x y : ℝ} {i j : I} {t w e : I → ℝ}

def prior (t : I → ℝ) (S : Finset I) (i : I) := S.filter fun j => t j < t i
def nextSet (t : I → ℝ) (S : Finset I) (i : I) := S.filter fun j => t i < t j

def totalSign (e : I → ℝ) (S : Finset I) := ∑ i ∈ S, e i
def rise (e : I → ℝ) (S : Finset I) := (S.card:ℝ)+totalSign e S
def fall (e : I → ℝ) (S : Finset I) := (S.card:ℝ)-totalSign e S

structure Signs (e : I → ℝ) (S : Finset I) : Prop where
  all : ∀ i ∈ S, e i = 1 ∨ e i = -1

theorem Signs.restrict (he : Signs e S) (ht : T ⊆ S) : Signs e T :=
  ⟨fun i hi => he.all i (ht hi)⟩

theorem Signs.bound (he : Signs e S) : |totalSign e S| ≤ (S.card:ℝ) := by
  refine (abs_sum_le_sum_abs ..).trans ?_
  rw [show (S.card:ℝ)=∑ _ ∈ S, (1:ℝ) by simp]
  exact sum_le_sum fun i hi => by rcases he.all i hi with h|h <;> simp [h]

theorem Signs.rise_nn (he : Signs e S) : 0 ≤ rise e S := by
  unfold QXY.Polar.rise
  linarith [(abs_le.mp he.bound).1]

theorem Signs.fall_nn (he : Signs e S) : 0 ≤ fall e S :=
  sub_nonneg.mpr (abs_le.mp he.bound).2

theorem Signs.up (he : Signs e S) (ht : T ⊆ S) : rise e T ≤ rise e S := by
  have h := (he.restrict (sdiff_subset (s:=S) (t:=T))).rise_nn
  unfold QXY.Polar.rise totalSign at *
  rw [← sum_sdiff ht,← card_sdiff_add_card_eq_card ht,Nat.cast_add]
  linarith

theorem Signs.down (he : Signs e S) (ht : T ⊆ S) : fall e T ≤ fall e S := by
  have h := (he.restrict (sdiff_subset (s:=S) (t:=T))).fall_nn
  unfold QXY.Polar.fall totalSign at *
  rw [← sum_sdiff ht,← card_sdiff_add_card_eq_card ht,Nat.cast_add]
  linarith

theorem sign_parts (ht : Set.InjOn t S) (hi : i ∈ S) :
    totalSign e S = totalSign e (prior t S i) + e i + totalSign e (nextSet t S i) := by
  have he : S = insert i (prior t S i ∪ nextSet t S i) := by
    ext j
    simp only [mem_insert,mem_union,prior,nextSet,mem_filter]
    exact ⟨fun hj => (lt_trichotomy (t j) (t i)).elim (fun h => .inr (.inl ⟨hj,h⟩))
      (fun h => h.elim (fun h => .inl (ht hj hi h)) (fun h => .inr (.inr ⟨hj,h⟩))),
      fun h => h.elim (fun h => h.symm ▸ hi) (fun h => h.elim And.left And.left)⟩
  have hd : Disjoint (prior t S i) (nextSet t S i) := disjoint_left.mpr
    fun _ ha hb => ((mem_filter.mp ha).2).not_gt (mem_filter.mp hb).2
  have hn : i ∉ prior t S i ∪ nextSet t S i := by simp [prior,nextSet]
  conv_lhs => rw [he,totalSign,sum_insert hn,sum_union hd]
  unfold totalSign
  ring

structure Segment (S : Finset I) (u h : ℝ) (t e w : I → ℝ) : Prop where
  hh : 0 ≤ h
  ht : Set.InjOn t S
  signs : Signs e S
  mid : ∀ i ∈ S, w i = u+h*(2*totalSign e (prior t S i)+e i)
  lo : -1 < u - h*fall e S
  hi : u + h*rise e S < 1

end QXY.Polar
