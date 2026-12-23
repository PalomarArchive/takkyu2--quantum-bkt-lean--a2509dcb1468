module

public import QXY.ActiveSupply
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Convex mixtures of pinned faces are preserved by interpolation and one-letter conditioning. -/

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


inductive OnFace (F : Mark.Field I) (S T : Finset I) : (Finset I → ℝ) → Prop
  | fixed {B : Finset I} (hs : B ⊆ S) (hd : Disjoint T B) :
      OnFace F S T (fun A => F.logValue (A ∪ B))
  | line {φ ψ : Finset I → ℝ} {v : ℝ} (h : OnFace F S T φ) (h' : OnFace F S T ψ) (hv : v ∈ Set.Icc (0:ℝ) 1) :
      OnFace F S T (Mark.mix v φ ψ)

namespace OnFace
variable (h : OnFace F S T φ)
include h

theorem restrict (ha : A ⊆ T) : OnFace F S A φ := by
  induction h with
  | fixed hs hd => exact fixed hs (hd.mono_left ha)
  | line _ _ hv ih ih' => exact line ih ih' hv

theorem pin (hs : T ⊆ S) (ha : insert i A ⊆ T) (hi : i ∉ A) :
    OnFace F S A (fun B => φ (insert i B)) := by
  induction h with
  | @fixed B hb hd =>
    have h₁ := fixed (F:=F) (insert_subset (hs (ha (mem_insert_self ..))) hb)
      (disjoint_insert_right.mpr ⟨hi,hd.mono_left (insert_subset_iff.mp ha).2⟩)
    simpa only [insert_union,union_insert] using h₁
  | line _ _ hv ih ih' => exact line ih ih' hv

theorem walk (hs : T ⊆ S) (ha : insert i A ⊆ T) (hi : i ∉ A)
    (hv : v ∈ Set.Icc (0:ℝ) 1) :
    OnFace F S A (Mark.mix v φ (fun B => φ (insert i B))) :=
  line (h.restrict (insert_subset_iff.mp ha).2) (h.pin hs ha hi) hv

theorem varying (hu : 0 ≤ u) (hu' : u ≤ 2) (ht : Chronology F S t e)
    (hm : Reads A q w u 1) (hw : ∀ j, 1 ≤ w j) (hs : T ⊆ S)
    (ha : insert i A ⊆ T) (hi : i ∉ A)
    (hR : F.h * ∑ j ∈ S, w j ≤ R) (hc : |F.c| ≤ a) (hr : a+R < 1) :
    logAmp F.c - errorBase a R - 2*riseRate a*F.h*(∑ j ∈ opposite S e i, w j) ≤
      avg A.powerset q (deltaOn φ i) ∧
    avg A.powerset q (deltaOn φ i) ≤ logAmp F.c + errorTop a R := by
  induction h with
  | @fixed B hb hd =>
    have hi' : i ∉ A ∪ B := fun hi' => (mem_union.mp hi').elim hi
      (disjoint_left.mp hd (ha (mem_insert_self ..)))
    unfold deltaOn
    simpa only [deltaOn,insert_union] using hm.log_interval hw hu hu' ht
      (union_subset (ha.trans hs) hb) hi' hR hc hr
  | @line f g x _ _ hv ih ih' =>
    have he : deltaOn (Mark.mix x f g) i = fun A => (1-x)*deltaOn f i A + x*deltaOn g i A := by
      funext B; unfold Mark.mix deltaOn; ring
    rw [he,avg_add,avg_mul,avg_mul]
    have hx := sub_nonneg.mpr hv.2
    constructor
    · linarith only [mul_le_mul_of_nonneg_left ih.1 hx,mul_le_mul_of_nonneg_left ih'.1 hv.1]
    linarith only [mul_le_mul_of_nonneg_left ih.2 hx,mul_le_mul_of_nonneg_left ih'.2 hv.1]

end OnFace

end QXY.Cascade
