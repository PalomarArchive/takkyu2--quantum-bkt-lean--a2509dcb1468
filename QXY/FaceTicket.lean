module

public import QXY.LastLetter
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! One numerical condition ensures both child faces and an explicit lower probability for the unmarked branch. -/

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

variable {N J K D₀ m₀ k₀ : ℕ} {a₀ : ℝ}

def Ticket (N m : ℕ) (a₀ a H u p : ℝ) :=
  ∃ W, FinalStep N m a H u W ∧ 0 ≤ p ∧
    p*exp (logAmp a₀ + topBill a H W (↑(N-1:ℕ))) ≤ u

def Legal (N j : ℕ) (a₀ a H u : ℝ) :=
  j = 0 ∨ Ticket N (j-1) a₀ a H u 0

theorem Ticket.branch (hp : Ticket N m a₀ a H u p) (h : Cell a₀ a H u)
    (hb : Belongs F a₀ a H) (ht : Chronology F S t e)
    (hs : T ∪ insert i B ⊆ S) (hd : Disjoint T (insert i B))
    (hi : i ∉ B) (hn : B.card+T.card+1=N) (hm : T.card=m) :
    0 ≤ face u F.weight T (insert i B) ∧ 0 ≤ face u F.weight (insert i T) B ∧
      p * face u F.weight T (insert i B) ≤ u * face u F.weight T B := by
  obtain ⟨W,hw,hp,hq⟩ := hp
  have he := ht.sub hs
  have hh : (T ∪ insert i B).card = N := by
    rw [card_union_of_disjoint hd,card_insert_of_notMem hi]; omega
  have ha := (hw.proof.face_pos h hb he hh hd (Subset.refl _) hm (hw.room h)).le
  obtain ⟨hi',hd'⟩ := disjoint_insert_right.mp hd
  have hx : i ∉ T ∪ B := fun ht => (mem_union.mp ht).elim hi' hi
  have hx' : insert i T ∪ B ⊆ T ∪ insert i B := by rw [insert_union,union_insert]
  have hx'' := (union_subset_union (subset_insert ..) (Subset.refl _)).trans hx'
  refine ⟨ha,hw.last h hb he hh hd' hx' hm hx,?_⟩
  obtain ⟨G,hl,_⟩ := hw.proof.checked h hb he hh
  have hv := hl.upper he hx' hm hd' hx hb.mesh (h.base.trans hb.center) (hb.abs h) hw.short
  have hr := h.range hb (S:=T ∪ insert i B) (le_of_eq (congrArg _ hh)) (hw.room h)
  have hP := hw.proof.face_pos h hb he hh hd' hx'' hm (hw.room h)
  rw [pinned_eq hx'' hr] at hP
  rw [pinned_eq (Subset.refl _) hr,pinned_eq hx'' hr]
  refine (mul_le_mul_of_nonneg_left hv hp).trans ?_
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ hP.le
  rw [card_union_of_disjoint hd',show T.card+B.card=N-1 by omega,exp_add]
  rw [exp_add] at hq
  exact le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (amp_order h.base hb.center (hb.upper.trans_lt h.ceiling)) (exp_pos _).le) hp) hq

theorem Legal.valid (hp : Legal (B.card+T.card) T.card a₀ a H u) (h : Cell a₀ a H u)
    (hb : Belongs F a₀ a H) (ht : Chronology F S t e) (hs : T ∪ B ⊆ S)
    (hd : Disjoint T B) : 0 ≤ face u F.weight T B := by
  induction T using Finset.induction_on with
  | empty =>
    rw [face_blank]
    exact prod_nonneg fun _ _ => sqrt_nonneg _
  | @insert i T hi _ =>
    rw [card_insert_of_notMem hi,← add_assoc] at hp
    have hp' : Ticket (B.card+T.card+1) T.card a₀ a H u 0 := by
      simpa only [Legal,Nat.add_sub_cancel,
        Nat.succ_ne_zero,false_or] using hp
    rw [insert_union,← union_insert] at hs
    obtain ⟨he,hd⟩ := disjoint_insert_left.mp hd
    exact (hp'.branch h hb ht hs (disjoint_insert_right.mpr ⟨hi,hd⟩) he (by omega) rfl).2.1

end QXY.Cascade
