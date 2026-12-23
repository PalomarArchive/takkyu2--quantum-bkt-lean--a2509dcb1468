module

public import QXY.IncidentMask
public import QXY.CalendarMean
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Each jump pays exactly two endpoint factors, independently of the history. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Weave

open QXY.Ray QXY.Rough QXY.Mark QXY.Polar QXY.Cascade QXY.Mosaic

variable {m n d l : ℕ} {t : Times d l}

theorem sum_incident (S : Finset (Moment n)) :
    ∑ x, (inc x S).card = 2*S.card := by
  simp only [inc,card_filter]
  rw [sum_comm]
  have he (v : Moment n) :
      univ.filter (fun x => hit x v.2) = ({src v.2,dst v.2} : Finset (Site n)) := by
    ext x; rw [Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton]; simp [hit]
  have hg (v : Moment n) : (∑ x, if hit x v.2 then (1:ℕ) else 0) = 2 := by
    rw [← card_filter,he,card_insert_of_notMem (by simp [src_ne_dst]),card_singleton]
  simp only [hg,sum_const,smul_eq_mul,mul_comm]

theorem ratio_prod (u : Fin l → Arc n) (ht : Function.Injective t) :
    (∏ x, Book.lightRatio^(inc x (univ.image (momentAt u t))).card) = (Book.lightRatio^2)^l := by
  rw [prod_pow_eq_pow_sum,sum_incident,card_image_of_injective _ (moment_inj u ht),
    card_univ,Fintype.card_fin,pow_mul]

end QXY.Weave
