module

public import QXY.TurnCost
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A diagonal correction pays for two copies of each lower marginal. -/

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

variable {lft opp : I → Prop}

def surcharge (lft opp : I → Prop) (d : I → ℝ) (b : I → I → ℝ) (j k : I) :=
  keep lft d j * keep lft d k + rest lft d j * rest lft d k -
    3*(turn lft opp b j k + turn lft opp b k j)

theorem surcharge_same (hl : lft j ↔ lft k) (opp : I → Prop) (d : I → ℝ) (b : I → I → ℝ) :
    surcharge lft opp d b j k = d j*d k := by
  by_cases h : lft k <;> simp [surcharge,keep,rest,turn,hl,h]

theorem surcharge_diff (hl : ¬(lft j ↔ lft k)) (opp : I → Prop) (d : I → ℝ)
    (hb : b j k = b k j) :
    surcharge lft opp d b j k = if opp j ∨ opp k then -3*b j k else 0 := by
  by_cases h : lft k
  · have hh : ¬lft j := fun he => hl (iff_of_true he h)
    simp [surcharge,keep,rest,turn,h,hh,← hb,or_comm]
    split <;> ring
  have hh : lft j := by by_contra he; exact hl (iff_of_false he h)
  simp [surcharge,keep,rest,turn,h,hh]
  split <;> ring

theorem Window.point_floor (h : Window T d w f b) (hc : Chronology F S t e)
    (hi : i ∈ S) (h₀ : i ∉ T) (ht : T ⊆ S) (hj : j ∈ T) (hk : k ∈ T) :
    surcharge (leftOf F i) (unlike e i) d b j k * F.h^2 ≤ b j k * triple F i j k +
      if k = j then f j * F.a j i^2 else 0 := by
  have hy : j ≠ i := fun he => h₀ (he ▸ hj)
  have hz : k ≠ i := fun he => h₀ (he ▸ hk)
  by_cases hl : leftOf F i j ↔ leftOf F i k
  · rw [surcharge_same hl,cross_eq hc hi (ht hj) (ht hk) hy hz hl]
    by_cases he : k = j
    · subst k
      have hm : F.a j i^2 = F.h^2 := by
        rcases (pair_sign hc (ht hj) hi hy.symm).1 with hu|hu <;> rw [hu]; ring
      rw [ite_eq_left rfl,hm,h.repeatAt _ hj,← add_mul]
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      linarith only [mul_le_mul_of_nonneg_left (h.top j hj) (h.nn _ hj),(h.single _ hj).1]
    rw [ite_eq_right he,add_zero]
    exact mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_left (h.single _ hk).1 (h.nn _ hj)).trans
        (h.ordered _ hj _ hk (Ne.symm he))) (sq_nonneg _)
  have hn : k ≠ j := fun he => hl (he ▸ Iff.rfl)
  rw [surcharge_diff hl _ _ (h.comm _ hj _ hk),ite_eq_right hn,add_zero]
  split
  next _ =>
    linarith only [mul_le_mul_of_nonneg_left (triple_floor F i j k) (h.pair_pos hj hk)]
  next h' =>
    have hu : e j = e i := by by_contra he; exact h' (Or.inl he)
    have hv : e k = e i := by by_contra he; exact h' (Or.inr he)
    rw [parallel_cross hc hi (ht hj) (ht hk) hy hz hu hv,zero_mul]
    exact mul_nonneg (h.pair_pos hj hk) (sq_nonneg _)

end QXY.Cascade
