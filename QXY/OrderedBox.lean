module

public import QXY.FaceCost
public import QXY.FieldCube
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Clock insertion bounds that keep the central amplitude separate from the losses. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Polar

open QXY.Mark QXY.Ray
variable {I : Type} {S T A B : Finset I} {i j k : I} {F : Mark.Field I}
variable {a b c x y z R D W : ℝ} {f g w : Finset I → ℝ}


theorem ordered_cage (hF : ∀ V, Ordered F V) (hy : 1 ≤ y) (hr : a+R < 1) (hw : W*F.h ≤ R)
    (hc : |F.c| ≤ a)
    (hd : Disjoint S B) (hs : S.card*y+B.card ≤ W) :
    Cage S y (logAmp F.c - debit a R) (logAmp F.c + credit a R) (fun A => F.logValue (A ∪ B)) := by
  constructor
  intro T U i ht hi hu hd'
  have hn := hd.mono_left ht
  have he : Disjoint (insert i T) (U ∪ B) := disjoint_union_right.mpr ⟨hd',hn⟩
  obtain ⟨hb,hT⟩ := disjoint_insert_left.mp he
  have hh : ((insert i T).card:ℝ)+U.card ≤ S.card := by
    exact_mod_cast (show (insert i T).card+U.card ≤ S.card by
      rw [← card_union_of_disjoint hd']; exact card_le_card (union_subset ht hu))
  rw [card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one] at hh
  have hk : ((T.card:ℝ)*y+(U ∪ B).card+1)*F.h ≤ R := by
    apply le_trans _ hw
    apply mul_le_mul_of_nonneg_right _ F.nn
    rw [card_union_of_disjoint (hd.mono_left hu),Nat.cast_add]
    linarith [mul_le_mul_of_nonneg_right hh (zero_le_one.trans hy),
      mul_le_mul_of_nonneg_left hy (Nat.cast_nonneg (α := ℝ) U.card)]
  apply (insertion_cost hy hT (fun hh => (mem_union.mp hh).elim hi hb) (hF _) hk hc hr).congr
  intro A _
  simp only [deltaOn,union_assoc,insert_union]


variable {u α β : ℝ}

theorem ordered_box (hF : ∀ V, Ordered F V)
    (hv : Mark.Valid u y (logAmp F.c - debit a R)) (hr : a+R < 1)
    (hw : W*F.h ≤ R) (hc : |F.c| ≤ a)
    (ha : α ≤ Real.exp (logAmp F.c - debit a R)-u)
    (hb : Real.exp (logAmp F.c + credit a R)-u ≤ β) :
    FaceBound F.weight u y W α β := by
  refine face_by_log hv (fun hd hs => ordered_cage hF hv.mag hr hw hc hd hs) ?_ ha hb
  intro A hA
  refine F.log_prod (y := 1) le_rfl hr ?_
  linarith [mul_le_mul_of_nonneg_right hA F.nn]

end QXY.Polar
