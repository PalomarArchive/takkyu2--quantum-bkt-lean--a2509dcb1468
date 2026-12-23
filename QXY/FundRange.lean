module

public import QXY.LossBudget
public import QXY.EarlyCrop
public import QXY.OrderedBox
public import QXY.DeletionBand
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Matching upper and lower bounds up to the end of a certified chronological deletion interval. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Polar

open QXY.Mark QXY.Ray
variable {I : Type} {S T A B : Finset I} {i j k : I} {F : Mark.Field I}
variable {a b c x y z R D W : ℝ} {f g w : Finset I → ℝ}

namespace Fund
variable {P : Budget} {H : Fund P} {D : ℕ} {h : ℝ} {t e : I → ℝ}

def Box (H : Fund P) (f : Finset I → ℝ) := FaceBound f H.u P.y P.W 0 H.β

theorem Box.easy (hf : H.Box f) (hs : S.card ≤ P.K) : 0 ≤ Zp H.u f S := by
  have hh := mul_le_mul_of_nonneg_right (show (S.card:ℝ) ≤ P.K by exact_mod_cast hs)
    (show 0 ≤ P.y by linarith [P.slope])
  exact (FaceBound.cap hf (by linarith [P.slope]) H.value (by linarith [P.slope,P.basic] :
    (S.card:ℝ)*P.y ≤ P.W)).1.le

theorem Box.backed (hf : H.Box f) (S : Finset I) :
    H.returns.Valid P.K H.u f S := by
  refine ⟨P.complete,H.blank,fun _ _ => hf.easy,fun j hj => ?_,?_⟩
  · exact le_antisymm ((H.end_paid j).trans ((P.complete j).2 hj).le) (le_max_left ..)
  intro T B i hi hd _ he
  have ha : ((T.card:ℝ)+1)*P.y+B.card ≤ P.W := le_of_not_gt (fun hz => he (H.stops hz))
  have h₁ := disjoint_insert_right.mp hd
  have h₂ : Disjoint (insert i T) B := disjoint_insert_left.mpr ⟨hi,h₁.2⟩
  have hp := (FaceBound.pos hf hd
    (by rw [card_insert_of_notMem hi]; push_cast; linarith [P.slope])).le
  have hq := (FaceBound.pos hf h₂ (by rw [card_insert_of_notMem h₁.1]; push_cast; exact ha)).le
  have hr : 0 ≤ face H.u f T B :=
    (FaceBound.pos hf h₁.2 (by linarith [P.slope])).le
  refine ⟨hp,hq,?_⟩
  change H.d*face _ f T (insert i B) ≤ _
  rw [face_step _ _ _ h₁.1]
  linarith only [mul_le_mul_of_nonneg_left (FaceBound.ratio hf h₂ h₁.1 ha).2 H.lower,
    mul_le_mul_of_nonneg_right H.hold hr]

def cut (H : Fund P) (F : Mark.Field I) := harvest H.u F.weight P.weight

theorem Box.lower (hf : H.Box F.weight) (S : Finset I) :
    (1-H.bill S.card 0)*F.weight S ≤ H.cut F S :=
  (mul_le_mul_of_nonneg_right (le_max_right ..) (F.nonnegative S)).trans
    (H.returns.lower (hf.backed S))

theorem Box.prepared (hf : H.Box F.weight) (a : Chronology F S t e)
    (hb : Band x h H.u P.K P.N D) (hc : |F.c| ≤ x) (hh : F.h ≤ h) :
    (P.plan D hb.more.le).Prepared H.u F.weight S := by
  refine ⟨H.blank,F.nonnegative,?_,fun _ _ => hf.easy,?_⟩
  · intro A B _ hd hv
    change P.y*A.card+B.card ≤ P.W at hv
    exact (FaceBound.pos hf hd (by rwa [mul_comm])).le
  intro T ht hl hu
  exact hb.remove (a.sub ht) hc hh hl.le hu

theorem Box.pays (hf : H.Box F.weight) (a : Chronology F S t e)
    (hb : Band x h H.u P.K P.N D) (hc : |F.c| ≤ x) (hh : F.h ≤ h) (hs : S.card ≤ D) :
    H.cut F S ≤ F.weight S :=
  (P.plan D hb.more.le).upper_bound (hf.prepared a hb hc hh) hs

end Fund

end QXY.Polar
