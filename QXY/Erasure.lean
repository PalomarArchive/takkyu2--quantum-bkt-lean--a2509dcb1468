module

public import QXY.Chronology
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Exact comparison with the upward deletion calculation, for either sign of a clock. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Polar

open QXY.Mark QXY.Ray

variable {I : Type} {S T : Finset I} {u h x y : ℝ} {i j : I} {t w e : I → ℝ}

variable {F : Mark.Field I} {r : ℝ}


theorem Chronology.charge (a : Chronology F S t e) (hi : i ∈ S) (he : e i = 1) :
    F.logValue (S.erase i) - F.logValue S =
      eraseCharge t (fun j => F.atHop j S) S F.h i := by
  have hh (j : I) : F.atHop j S = F.atHop j (S.erase i) + F.a j i :=
    by simpa only [insert_erase hi] using F.atHop_insert j (notMem_erase i S)
  have h₁ (j : I) (hj : j ∈ prior t S i) :
      F.atHop j (S.erase i) = F.atHop j S + F.h := by
    have hv := (a.early i hi j (mem_filter.mp hj).1 (mem_filter.mp hj).2).2
    rw [hh j,hv,he]
    ring
  have h₂ (j : I) (hj : j ∈ nextSet t S i) :
      F.atHop j (S.erase i) = F.atHop j S - F.h := by
    have hv := (a.early j (mem_filter.mp hj).1 i hi (mem_filter.mp hj).2).1
    rw [hh j,hv,he]
    ring
  unfold Mark.Field.logValue eraseCharge
  rw [← add_sum_erase S _ hi,sum_earlier _ a.ht hi,sum_earlier _ a.ht hi,
    sum_congr rfl (fun j hj => congrArg logAmp (h₁ j hj)),
    sum_congr rfl (fun j hj => congrArg logAmp (h₂ j hj)),
    sum_sub_distrib,sum_sub_distrib]
  ring

theorem Chronology.reduced (a : Chronology F S t e) (hc : 0 ≤ F.c)
    (hx : F.c+F.h*S.card < 1) (hi : i ∈ S) :
    F.logValue (S.erase i) - F.logValue S ≤ -logAmp (F.c+F.h*S.card)+
      (logAmp (F.c+F.h*(e i*totalSign e S))-logAmp (F.c-F.h*(e i*totalSign e S)))/2 := by
  rcases a.signs.all i hi with he|he
  · rw [a.charge hi he,he,one_mul]
    exact remove_up (a.segment hc hx) hc hx hi he
  have hr : (-e) i = 1 := by rw [Pi.neg_apply,he,neg_neg]
  have ht : e i*totalSign e S = totalSign (-e) S := by
    simp [he,totalSign]
  rw [a.rewind.charge hi hr,ht]
  exact remove_up (a.rewind.segment hc hx) hc hx hi hr

theorem as_log {T : Finset I} (F : Mark.Field I)
    (hx : |F.c|+F.h*S.card < 1) (ht : T ⊆ S) : F.weight T = Real.exp (F.logValue T) := by
  exact F.log_prod (y:=1) le_rfl hx (by
    rw [mul_one,mul_comm F.h]
    exact add_le_add_right (mul_le_mul_of_nonneg_right
      (by exact_mod_cast card_le_card ht) F.nn) _)

theorem Chronology.individual (a : Chronology F S t e) (hc : 0 ≤ F.c)
    (hx : F.c+F.h*S.card < 1) (hi : i ∈ S) :
    F.weight (S.erase i) ≤ Real.exp (-logAmp (F.c+F.h*S.card)) *
      rebate F.c (F.h*(e i*totalSign e S))*F.weight S := by
  have hr : |F.c|+F.h*S.card < 1 := by rwa [abs_of_nonneg hc]
  rw [as_log F hr (erase_subset ..),as_log F hr (Subset.refl S),
    rebate,← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
  linarith only [a.reduced hc hx hi]

end QXY.Polar
