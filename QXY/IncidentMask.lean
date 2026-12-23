module

public import QXY.LocalPayment
public import QXY.PaintSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Sum over the exact set of discarded vertices and bound the probability of a prescribed subset. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Weave

open QXY.Ray QXY.Rough QXY.Mark QXY.Polar QXY.Cascade QXY.Mosaic

open QXY.Ray QXY.Rough QXY.Pulse
variable {m n d : ℕ} {x : Site n} {a : Arc n} {σ τ : State m n}

variable {s t : Frame n d}

def measured (σ τ : State m n) (s : Frame n d) :=
  (∏ x, combined σ τ x s) * bit (balanced σ τ s)

theorem measured_nn (σ τ : State m n) (s : Frame n d) : 0 ≤ measured σ τ s :=
  mul_nonneg (prod_nonneg fun _ _ => combined_nn ..) (bit_nn _)

theorem measured_bound (σ τ : State m n) (s : Frame n d) :
    measured σ τ s ≤ Book.maximum^Fintype.card (Site n) := by
  rw [measured,← card_univ,← prod_const]
  exact (mul_le_of_le_one_right (prod_nonneg fun _ _ => combined_nn ..) (bit_le _)).trans
    (prod_le_prod₀ (fun _ _ => combined_nn ..) fun _ _ => combined_bound ..)

variable {m n d : ℕ} (σ τ : State m n) (B : Finset (Site n)) (s : Frame n d)

def label (x : Site n) :=
  if x ∈ B then discarded σ τ x s else offered σ τ x s

def paint := ∏ x, label σ τ B s x
def showing := law Mosaic.speed s * paint σ τ B s * bit (balanced σ τ s)

theorem paint_nn : 0 ≤ paint σ τ B s := by
  refine prod_nonneg fun x _ => ?_
  rw [label]; split
  · exact discarded_nn ..
  exact offered_nn ..

theorem paint_bound : paint σ τ B s ≤ Book.maximum^Fintype.card (Site n) := by
  rw [paint,← card_univ,← prod_const]
  refine prod_le_prod₀ (fun x _ => ?_) fun x _ => ?_
  · rw [label]; split
    · exact discarded_nn ..
    exact offered_nn ..
  refine le_trans ?_ (combined_bound σ τ x s)
  rw [label,combined]; split
  · exact le_add_of_nonneg_right (offered_nn ..)
  exact le_add_of_nonneg_left (discarded_nn ..)

theorem show_weight (d : ℕ) : Weight (showing (d := d) σ τ B) :=
  ((law_weight Mosaic.speed_pos.le d).test (paint_nn σ τ B) (paint_bound σ τ B)).mask _

theorem sum_showing :
    (∑ D, showing σ τ D s) = law Mosaic.speed s * measured σ τ s := by
  unfold showing measured paint label
  rw [← sum_mul,← mul_sum,sum_select (fun x => discarded σ τ x s) (fun x => offered σ τ x s)]
  rw [mul_assoc]; rfl

def defect (σ τ : State m n) (s : Frame n d) (x : Site n) :=
  (cost m n).value σ τ (book s) x

theorem require_bad (hm : Size m) (S : Finset (Site n)) :
    (∑ D, showing σ τ D s * bit (S ⊆ D)) ≤
      law Mosaic.speed s * measured σ τ s * ∏ x ∈ S, defect σ τ s x := by
  by_cases h : balanced σ τ s
  · simp only [showing,bit_true h,mul_one,measured,paint,label,mul_assoc,← mul_sum]
    rw [select_subset (fun x => discarded σ τ x s) (fun x => offered σ τ x s)]
    apply mul_le_mul_of_nonneg_left _ ((law_weight Mosaic.speed_pos.le d).nn s)
    have he : (∏ x ∈ S, defect σ τ s x) = ∏ x, if x ∈ S then defect σ τ s x else 1 := by
      rw [prod_ite_mem,univ_inter]
    rw [he,← prod_mul_distrib]
    refine prod_le_prod₀ ?_ ?_
    · intro x _
      split
      · exact discarded_nn ..
      exact combined_nn ..
    intro x _
    by_cases hx : x ∈ S
    · rw [ite_eq_left hx,ite_eq_left hx,defect,mul_comm]
      exact local_payment hm σ τ x s
    rw [ite_eq_right hx,ite_eq_right hx,mul_one]
    exact le_rfl
  simp [showing,measured,bit_false h]

end QXY.Weave
