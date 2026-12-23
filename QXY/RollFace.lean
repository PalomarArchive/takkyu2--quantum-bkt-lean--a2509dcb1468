module

public import QXY.CropTail
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Averaging the last position of a signed inversion among all processed clocks. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Polar

open QXY.Mark

variable {I : Type} {S V A B T : Finset I} {i : I} {u p : ℝ} {f : Finset I → ℝ}
  {v w : ℕ → ℝ} {j N K H D : ℕ}


def pull (u : ℝ) (f : Finset I → ℝ) (w : ℕ → ℝ) (V B : Finset I) :=
  invert u (fun A => w A.card * face u f A B) V

def shareLast (w : ℕ → ℝ) (i : I) (A : Finset I) :=
  if i ∈ A then w (A.card-1) else w A.card

theorem pull_step (u : ℝ) (f : Finset I → ℝ) (w : ℕ → ℝ) (B : Finset I) (hi : i ∉ V) :
    pull u f w V (insert i B) =
      invert u (fun A => shareLast w i A * face u f A B) (insert i V) := by
  rw [pull,invert_insert _ _ hi,← invert_lin]
  refine invert_congr _ fun A ha => ?_
  have hn := mt (@ha i) hi
  rw [face_step _ _ _ hn,shareLast,shareLast,ite_eq_right hn,
    ite_eq_left (mem_insert_self ..),card_insert_of_notMem hn,Nat.add_sub_cancel]
  ring

def rollStep (w : ℕ → ℝ) (k j : ℕ) := (k-(j:ℝ))*w j + j*w (j-1)

theorem last_total (w : ℕ → ℝ) (ha : A ⊆ V) :
    ∑ i ∈ V, shareLast w i A = rollStep w V.card A.card := by
  have hg : V.filter (· ∈ A) = A := by ext; simp [and_iff_right_of_imp (@ha _)]
  have he : ∑ i ∈ V, shareLast w i A =
      ∑ i ∈ V, ((if i ∈ A then w (A.card-1)-w A.card else 0) + w A.card) := by
    refine sum_congr rfl fun i _ => ?_
    unfold shareLast
    split <;> ring
  rw [he,sum_add_distrib,← sum_filter,hg,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,rollStep]
  ring

theorem pull_sum (u : ℝ) (f : Finset I → ℝ) (w : ℕ → ℝ) (V B : Finset I) :
    (∑ i ∈ V, pull u f w (V.erase i) (insert i B)) =
      pull u f (rollStep w V.card) V B := by
  have he (i : I) (hi : i ∈ V) :
      pull u f w (V.erase i) (insert i B) =
        invert u (fun A => shareLast w i A * face u f A B) V := by
    rw [pull_step _ _ _ _ (notMem_erase _ _),insert_erase hi]
  rw [sum_congr rfl he,pull]
  unfold invert select
  rw [sum_comm]
  refine sum_congr rfl fun A ha => ?_
  rw [← mul_sum,← sum_mul,last_total _ (mem_powerset.mp ha)]

theorem pull_mono (hu : 0 ≤ u)
    (hv : ∀ A ⊆ V, v A.card ≠ w A.card → 0 ≤ face u f A B ∧ v A.card ≤ w A.card) :
    pull u f v V B ≤ pull u f w V B := by
  refine sum_le_sum fun A ha => ?_
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg hu _)
  by_cases he : v A.card = w A.card
  · simp only [he]; exact le_rfl
  have hh := hv _ (mem_powerset.mp ha) he
  exact mul_le_mul_of_nonneg_right hh.2 hh.1

theorem scale_pull (u : ℝ) (f : Finset I → ℝ) (w : ℕ → ℝ) (V B : Finset I) (p : ℝ) :
    p * pull u f w V B = pull u f (fun j => p*w j) V B := by
  simp only [pull,invert,select,mul_sum]
  exact sum_congr rfl fun _ _ => by ring

end QXY.Polar
