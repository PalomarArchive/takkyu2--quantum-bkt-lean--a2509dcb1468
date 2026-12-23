module

public import QXY.CubePositive
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Partial inversion with some of the events fixed and some still active. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Mark

open QXY.Ray

variable {I : Type} {S : Finset I} {a b y M : ℝ} {h f g : Finset I → ℝ}

variable {T B : Finset I} {u v z l r : ℝ} {i j : I}

open Real

def face (u : ℝ) (f : Finset I → ℝ) (S B : Finset I) :=
  Zp u (fun A => f (A ∪ B)) S

theorem face_blank (u : ℝ) (f : Finset I → ℝ) (B : Finset I) : face u f ∅ B = f B := by
  simp [face,Zp]

theorem face_final (u : ℝ) (f : Finset I → ℝ) (S : Finset I) : face u f S ∅ = Zp u f S := by
  simp [face]

theorem face_step (u : ℝ) (f : Finset I → ℝ) (B : Finset I) (hi : i ∉ S) :
    face u f S (insert i B) = u * face u f S B + face u f (insert i S) B := by
  simp only [face,Zp,invert_insert _ _ hi,union_insert,insert_union]
  ring

structure FaceBound (f : Finset I → ℝ) (u y W α β : ℝ) : Prop where
  pos : ∀ {S B}, Disjoint S B → S.card*y+B.card ≤ W → 0 < face u f S B
  ratio : ∀ {S B i}, Disjoint (insert i S) B → i ∉ S → (S.card+1:ℝ)*y+B.card ≤ W →
    α*face u f S B ≤ face u f (insert i S) B ∧
    face u f (insert i S) B ≤ β*face u f S B

variable {W α β : ℝ}

theorem face_by_log (hv : Valid u y l)
    (hc : ∀ {S B}, Disjoint S B → S.card*y+B.card ≤ W →
      Cage S y l r (fun A => g (A ∪ B)))
    (he : ∀ {A}, (A.card:ℝ) ≤ W → f A = bol g A)
    (ha : α ≤ exp l-u) (hb : exp r-u ≤ β) :
    FaceBound f u y W α β := by
  have hu {S B : Finset I} (h : S.card*y+B.card ≤ W) :
      face u f S B = Zp u (bol (fun A => g (A ∪ B))) S := by
    apply invert_congr
    intro A hA
    refine he ?_
    have hh : ((A ∪ B).card:ℝ) ≤ S.card+B.card := by
      exact_mod_cast (card_union_le A B).trans (Nat.add_le_add_right (card_le_card hA) _)
    linarith [mul_le_mul_of_nonneg_left hv.mag (Nat.cast_nonneg (α := ℝ) S.card)]
  constructor
  · intro S B hd h
    rw [hu h]
    exact (sound_cube hv (hc hd h)).1.1
  intro S B i hd hi h
  have ht : ((insert i S).card:ℝ)*y+B.card ≤ W := by
    rwa [card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one]
  have hs : S.card*y+B.card ≤ W := by linarith [hv.mag]
  rw [hu ht,hu hs]
  have hk := hc hd ht
  have hn := (sound_cube hv hk.smaller).1.1.le
  have hh := sound_edge hv hk hi
  exact ⟨(mul_le_mul_of_nonneg_right ha hn).trans hh.1,
    hh.2.trans (mul_le_mul_of_nonneg_right hb hn)⟩

theorem FaceBound.cap (hf : FaceBound f u y W α β) (hy : 1 ≤ y) (hu : 0 ≤ β)
    (hs : (S.card:ℝ)*y ≤ W) :
    0 < Zp u f S ∧ Zp u f S ≤ β^S.card * f ∅ := by
  have h := hf.pos (disjoint_empty_right S) (by simpa using hs)
  rw [face_final] at h
  refine ⟨h,?_⟩
  clear h
  induction S using Finset.induction_on with
  | empty => simp [Zp]
  | @insert i S hi ih =>
    rw [card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one] at hs
    have ht := hf.ratio (S := S) (disjoint_empty_right _) hi (by simpa using hs)
    rw [face_final,face_final] at ht
    rw [card_insert_of_notMem hi,pow_succ',mul_assoc]
    exact ht.2.trans (mul_le_mul_of_nonneg_left (ih (by linarith)) hu)

end QXY.Mark
