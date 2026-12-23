module

public import QXY.WidthRule
public import QXY.DeletionBand
public import QXY.EarnedLoss
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A finite scalar ladder supplies the full signed law at its final degree. -/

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

theorem Ladder.width (p : Ladder N a H u m W) : (N:ℝ) ≤ W := by
  cases p with
  | start => exact le_rfl
  | next _ hs => exact hs.check.1

theorem go_one (h : Cell a₀ a H u) (hb : Belongs F a₀ a H)
    (hw : 0 ≤ W) (he : a+H*W < 1) (hg : G ≤ premium a H u W) :
    NextBound F u (marginal a H) W G 1 a (H*W) (premium a H u W) 1 := by
  have hx : 0 ≤ F.c := h.base.trans hb.center
  have hu := h.blank
  refine ⟨hu,hb.abs h,mul_nonneg h.pitch hw,he,
    mul_le_mul_of_nonneg_left hb.mesh (mul_nonneg (by norm_num) (coeff_pos h.nn h.ceiling _)),
    mul_le_mul_of_nonneg_right hb.mesh hw,hg,le_rfl,le_rfl,?_,by simpa using hu.le⟩
  have hp : 0 ≤ premium a H u W := by unfold premium; positivity
  apply le_trans _ (mul_le_mul_of_nonneg_left (amp_order hx hb.upper h.ceiling) hp)
  rw [premium,div_mul_cancel₀ _ (exp_pos _).ne']

theorem Ladder.checked (p : Ladder N a H u m W) (h : Cell a₀ a H u)
    (hb : Belongs F a₀ a H) (ht : Chronology F S t e) (hs : S.card = N) :
    ∃ G, Link F S e u (marginal a H) m W G 1 ∧ (a+H*W < 1 → G ≤ premium a H u W) := by
  subst N
  induction p with
  | start =>
    have hh := first_link F S e u (marginal a H)
    refine ⟨0,⟨hh.cost,le_rfl,one_le_two,hh.given,?_⟩,?_⟩
    · exact fun T hs hm w hw φ hφ =>
        Reads.mono (hh.read T hs hm w hw φ hφ) (fun _ _ => le_rfl) one_le_two
    intro _
    have := h.blank
    unfold premium; positivity
  | @next m W V p hs ih =>
    obtain ⟨G,hg,hg'⟩ := ih
    have hw := (Nat.cast_nonneg _).trans p.width
    exact ⟨_,hg.advance (go_one h hb hw hs.short (hg' hs.short)) ht hs.check,
      premium_rises h hw hs.order⟩

theorem pinned_eq (hs : T ∪ B ⊆ S) (hx : |F.c|+F.h*S.card < 1) (u : ℝ) :
    face u F.weight T B = Zp u (bol (pinned F B)) T := by
  apply invert_congr
  intro A ha
  exact as_log F hx ((union_subset_union ha (Subset.refl _)).trans hs)

theorem Cell.range (h : Cell a₀ a H u) (hb : Belongs F a₀ a H)
    (hs : (S.card:ℝ) ≤ W) (he : a+H*W < 1) : |F.c|+F.h*S.card < 1 :=
  (add_le_add (hb.abs h) (mul_le_mul hb.mesh hs (Nat.cast_nonneg _) h.pitch)).trans_lt he

theorem Ladder.face_pos (p : Ladder N a H u m W) (h : Cell a₀ a H u)
    (hb : Belongs F a₀ a H) (ht : Chronology F S t e) (hs : S.card = N)
    (hd : Disjoint T B) (hh : T ∪ B ⊆ S) (hm : T.card = m)
    (he : a+H*N < 1) : 0 < face u F.weight T B := by
  obtain ⟨_,hl,_⟩ := p.checked h hb ht hs
  rw [pinned_eq hh (h.range hb (by rw [hs]) he)]
  exact hl.positive (union_subset_iff.mp hh).1 hm
    (OnFace.fixed (union_subset_iff.mp hh).2 hd)

end QXY.Cascade
