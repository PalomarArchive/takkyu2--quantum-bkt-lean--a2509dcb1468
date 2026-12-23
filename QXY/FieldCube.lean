module

public import QXY.FaceBound
public import QXY.JumpCost
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Simultaneous bounds for all choices of a fixed environment. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Mark

open QXY.Ray

variable {I : Type} {S : Finset I} {a b y M : ℝ} {h f g : Finset I → ℝ}

variable {T B : Finset I} {u v z l r : ℝ} {i j : I}

namespace Field

variable (F : Field I) {R : ℝ}

variable {W α β : ℝ}

theorem trapped (hy : 1 ≤ y) (hr : R < 1) (hw : W*F.h ≤ z) (hc : |F.c|+z ≤ R)
    (hd : Disjoint S B) (hs : S.card*y+B.card ≤ W) :
    Cage S y (-(toll R z)) (toll R z) (fun A => F.logValue (A ∪ B)) := by
  constructor
  intro T U i ht hi hu hd'
  have hn := hd.mono_left ht
  have he : Disjoint (insert i T) (U ∪ B) := disjoint_union_right.mpr ⟨hd',hn⟩
  obtain ⟨hb,hT⟩ := disjoint_insert_left.mp he
  have hh : ((insert i T).card:ℝ)+U.card ≤ S.card := by
    exact_mod_cast (show (insert i T).card+U.card ≤ S.card by
      rw [← card_union_of_disjoint hd']; exact card_le_card (union_subset ht hu))
  rw [card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one] at hh
  have hk : ((T.card:ℝ)*y+(U ∪ B).card+1)*F.h ≤ z := by
    apply le_trans _ hw
    apply mul_le_mul_of_nonneg_right _ F.nn
    rw [card_union_of_disjoint (hd.mono_left hu),Nat.cast_add]
    linarith [mul_le_mul_of_nonneg_right hh (zero_le_one.trans hy),
      mul_le_mul_of_nonneg_left hy (Nat.cast_nonneg (α := ℝ) U.card)]
  apply (F.jump_cost hy hr hT hk hc hi hb).inspected.congr
  intro A _
  simp only [deltaOn,union_assoc,insert_union]

theorem guarded_cube (hv : Valid u y (-(toll R z))) (hr : R < 1)
    (hw : W*F.h ≤ z) (hc : |F.c|+z ≤ R)
    (ha : α ≤ Real.exp (-(toll R z))-u) (hb : Real.exp (toll R z)-u ≤ β) :
    FaceBound F.weight u y W α β := by
  refine face_by_log hv (fun hd hs => F.trapped hv.mag hr hw hc hd hs) ?_ ha hb
  intro A hA
  refine F.log_prod (y := 1) le_rfl hr ?_
  linarith [mul_le_mul_of_nonneg_right hA F.nn]

end Field

end QXY.Mark
