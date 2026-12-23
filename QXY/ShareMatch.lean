module

public import QXY.SiteCharge
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The covered share dominates the retained term and has the requisite exact mean. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Weave

open QXY.Ray QXY.Rough QXY.Mark QXY.Polar QXY.Cascade QXY.Mosaic

variable {m n d : ℕ} {σ τ : State m n} {x : Site n} {a : Arc n} {b : Bool}
variable {s t : Frame n d} {u : Event (TypeArc n)} {E A : Finset (Moment n)} {j k l : ℕ}

def award (σ τ : State m n) (x : Site n) (E A : Finset (Moment n)) :=
  (program σ τ x).share (fieldAt σ τ x) E A
def tagged (σ τ : State m n) (x : Site n) (A : Finset (Moment n)) :=
  (program σ τ x).note (fieldAt σ τ x) A
def offered (σ τ : State m n) (x : Site n) (s : Frame n d) :=
  bit (Interior σ τ x) * tagged σ τ x (chosen x s) * grants σ τ x s

theorem award_nn (σ τ : State m n) (x : Site n) (E A : Finset (Moment n)) :
    0 ≤ award σ τ x E A := Book.share_nn (trust σ τ x).toCertified ..

theorem award_avg (σ τ : State m n) (x : Site n) (E : Finset (Moment n)) :
    fair E (award σ τ x E) = Book.lightRatio^E.card * (Mark.phase σ τ x).weight E := by
  rw [show award σ τ x E = (program σ τ x).share (fieldAt σ τ x) E from rfl,
    Book.share_eq_due,Book.due,fieldAt,Book.up_weight]

theorem mark_covered (ho : openSite σ τ x s) :
    grants σ τ x s * (program σ τ x).markup (spot x s).card ≤ 1 := by
  rw [grants,bit_true ho,one_mul,Book.markup]
  have h₁ := prod_le_prod₀ (s:=half x true)
    (f:=Mosaic.offer (cardAt σ τ s) (tone s clear)) (g:=fun a => exposure (extra σ τ x s a))
    (fun _ _ => Mosaic.offer_nn ..) (fun _ ha => fee_at ha)
  refine (mul_le_mul_of_nonneg_right h₁ (Real.exp_pos _).le).trans ?_
  simp only [exposure,← Real.exp_sum,sum_neg_distrib,← Real.exp_add,Real.exp_le_one_iff]
  linarith only [extra_bill ho]

theorem share_match (hm : Size m) (hs : Separate s) (hb : balanced σ τ s) :
    offered σ τ x s ≤ award σ τ x (spot x s) (chosen x s) := by
  rw [offered]
  by_cases hx : Interior σ τ x
  · rw [bit_true hx,one_mul,mul_comm]
    by_cases hh : grants σ τ x s = 0
    · rw [hh,zero_mul]; exact award_nn ..
    obtain ⟨w,hw⟩ := ordered_spot σ τ x hs
    refine (trust σ τ x).share_covers hw (hx.level hm) _
      (by rw [fieldAt,Book.up_h]; exact hm.mesh ..) ?_ (hop_strip hs hb hh)
      (grants_le ..) (mark_covered (grant_guard hh))
    exact Book.up_ends (hx.ends Prod.fst hs (hb x))
  rw [bit_false hx,zero_mul,zero_mul]
  exact award_nn ..

end QXY.Weave
