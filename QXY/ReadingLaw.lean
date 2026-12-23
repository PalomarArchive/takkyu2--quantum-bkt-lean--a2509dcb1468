module

public import QXY.PowerAttach
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Normalization and the first two conditional moments, with any fixed letters retained. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Cascade

open QXY.Mark QXY.Ray QXY.Polar

variable {I : Type} {S T A B : Finset I} {i j : I} {w f g e d : I → ℝ} {b : I → I → ℝ}
    {m l : ℕ} {x y z : ℝ}
variable {M u r p a v D R : ℝ} {q φ ψ : Finset I → ℝ} {F : Mark.Field I}
  {t : I → ℝ} {k : I}

theorem Reads.normalize (h : Reads T q w r M) :
    Reads T (fun A => M⁻¹*q A) w r 1 := by
  have hp := h.pos
  have hs (A) : coeff T (fun B => M⁻¹*q B) A = M⁻¹*coeff T q A := by
    simp only [coeff,Mark.mass,mul_sum,mul_assoc]
  constructor
  · exact one_pos
  · rw [hs,h.total,inv_mul_cancel₀ hp.ne']
  · intro A ha; rw [hs]
    exact mul_nonneg (by positivity) (h.nn A ha)
  · intro A ha j hj ht
    rw [hs,hs,mul_left_comm]
    exact mul_le_mul_of_nonneg_left (h.lo A ha j hj ht) (by positivity)
  intro A ha j hj ht
  rw [hs,hs,mul_left_comm (w j)]
  exact mul_le_mul_of_nonneg_left (h.high A ha j hj ht) (by positivity)

theorem Reads.oneSum (h : Reads T q w r 1) : ∑ A ∈ T.powerset, q A = 1 := by
  simpa [coeff,Mark.mass,bit] using h.total

theorem Reads.avg_const (h : Reads T q w r 1) (x : ℝ) : avg T.powerset q (fun _ => x) = x := by
  rw [avg,← sum_mul,h.oneSum,one_mul]

def oneAt (T B : Finset I) (q : Finset I → ℝ) (j : I) :=
  avg T.powerset q (fun A => seen (A ∪ B) j)

def twoAt (T B : Finset I) (q : Finset I → ℝ) (j k : I) :=
  avg T.powerset q (fun A => seen (A ∪ B) j * seen (A ∪ B) k)

theorem two_swap (T B : Finset I) (q : Finset I → ℝ) (j k : I) :
    twoAt T B q j k = twoAt T B q k j := avg_congr fun _ _ => mul_comm ..

theorem two_repeat (T B : Finset I) (q : Finset I → ℝ) (j : I) :
    twoAt T B q j j = oneAt T B q j :=
  avg_congr fun A _ => by unfold seen bit; split <;> norm_num

theorem Reads.fixed (h : Reads T q w r 1) (hj : j ∈ B) :
    oneAt T B q j = 1 := by
  simp only [oneAt,seen,bit_true (mem_union_right _ hj),h.avg_const]

theorem two_fixed (T : Finset I) (q : Finset I → ℝ) (hj : j ∈ B) (k : I) :
    twoAt T B q j k = oneAt T B q k := by
  simp only [twoAt,seen,bit_true (mem_union_right _ hj),one_mul]
  rfl

theorem one_open (T : Finset I) (q : Finset I → ℝ) (hj : j ∉ B) :
    oneAt T B q j = coeff T q {j} := by
  simp [oneAt,seen,avg,hj,coeff,Mark.mass]

theorem two_open (T : Finset I) (q : Finset I → ℝ) (hj : j ∉ B) (hk : k ∉ B) :
    twoAt T B q j k = coeff T q {j,k} := by
  simp [twoAt,seen,avg,hj,hk,coeff,Mark.mass,← bit_and,insert_subset_iff]

end QXY.Cascade
