module

public import QXY.RemainderBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! One-letter conditional bounds on signed moments of the marked variables. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Cascade

open QXY.Mark QXY.Ray QXY.Polar

variable {I : Type} {S T A B : Finset I} {i j : I} {w f g e d : I → ℝ} {b : I → I → ℝ}
    {m l : ℕ} {x y z : ℝ}
variable {M u r p a v D R : ℝ} {q φ ψ : Finset I → ℝ} {F : Mark.Field I}
  {t : I → ℝ} {k : I}

def coeff (T : Finset I) (q : Finset I → ℝ) (A : Finset I) := Mark.mass T q A

structure Reads (T : Finset I) (q : Finset I → ℝ) (w : I → ℝ) (r M : ℝ) : Prop where
  pos : 0 < M
  total : coeff T q ∅ = M
  nn : ∀ A ⊆ T, 0 ≤ coeff T q A
  lo : ∀ A ⊆ T, ∀ i ∈ T, i ∉ A → r * coeff T q A ≤ coeff T q (insert i A)
  high : ∀ A ⊆ T, ∀ i ∈ T, i ∉ A → coeff T q (insert i A) ≤ w i * coeff T q A

theorem Reads.mono (h : Reads T q w r M) (hf : ∀ j ∈ T, w j ≤ f j) (hs : p ≤ r) :
    Reads T q f p M where
  pos := h.pos
  total := h.total
  nn := h.nn
  lo A ha i hi he := le_trans (mul_le_mul_of_nonneg_right hs (h.nn A ha)) (h.lo A ha i hi he)
  high A ha i hi he := le_trans (h.high A ha i hi he) (mul_le_mul_of_nonneg_right (hf i hi) (h.nn A ha))

theorem Reads.le (h : Reads T q w r M) (hw : ∀ i, 1 ≤ w i) (ha : A ⊆ T) (hi : i ∈ T) :
    coeff T q (insert i A) ≤ w i * coeff T q A := by
  by_cases he : i ∈ A
  · rw [insert_eq_of_mem he]
    exact le_mul_of_one_le_left (h.nn A ha) (hw i)
  exact h.high A ha i hi he

theorem Reads.cap (h : Reads T q w r M) (hw : ∀ i, 1 ≤ w i) (ha : A ⊆ T) :
    coeff T q A ≤ (∏ i ∈ A, w i) * M := by
  induction A using Finset.induction_on with
  | empty => rw [h.total,prod_empty,one_mul]
  | @insert i A hi ih =>
    obtain ⟨hv,ht⟩ := insert_subset_iff.mp ha
    rw [prod_insert hi,mul_assoc]
    exact (h.high _ ht _ hv hi).trans (mul_le_mul_of_nonneg_left (ih ht) (zero_le_one.trans (hw i)))

theorem coeff_fix (u : ℝ) (φ : Finset I → ℝ) (hi : i ∉ T) (ha : i ∉ A) :
    coeff (insert i T) (select (-u) φ (insert i T)) (insert i A) =
      coeff T (select (-u) (fun B => φ (insert i B)) T) A := by
  unfold coeff Mark.mass
  rw [sum_powerset_insert hi]
  have hh (B : Finset I) (hB : B ∈ T.powerset) : i ∉ B := fun h => hi (mem_powerset.mp hB h)
  rw [sum_eq_zero (fun B hB => by
    rw [bit_false (show ¬insert i A ⊆ B from fun h => hh B hB (h (mem_insert_self ..))),mul_zero]),
    zero_add]
  refine sum_congr rfl fun B hB => ?_
  rw [select_insert _ _ hi (mem_powerset.mp hB)]
  rw [insert_subset_iff,and_iff_right (mem_insert_self ..)]
  rw [show A ⊆ insert i B ↔ A ⊆ B from ⟨fun h j hj =>
    (mem_insert.mp (h hj)).resolve_left (fun e => ha (e ▸ hj)),fun h => h.trans (subset_insert ..)⟩]

theorem coeff_zero (T : Finset I) (u : ℝ) (φ : Finset I → ℝ) :
    coeff T (select (-u) φ T) ∅ = Zp u φ T := mass_empty ..

end QXY.Cascade
