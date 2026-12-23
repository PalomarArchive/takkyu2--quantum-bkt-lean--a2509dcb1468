module

public import QXY.Coherent
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The kinetic energy is exactly four times the squared spin per site in the product trial state. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Rough

open Matrix QXY.Ray

variable {m n : ℕ}

theorem rise_diag (i : Digit m) :
    (coherent m * plus m) i i = (coherent m i i)*((m:ℝ)+1-i.val) := by
  rw [Matrix.mul_apply]
  by_cases h : i.val+1 < m+2
  · let j : Digit m := ⟨i.val+1,h⟩
    rw [sum_eq_single_of_mem j (mem_univ _) (fun k _ hk =>
      mul_eq_zero_of_right _ (by simp [plus,show k.val ≠ i.val+1 from fun he => hk (Fin.ext he)])),
      coherent_step (show j.val = i.val+1 from rfl),coherent,Matrix.of_apply,← sq,amplitude_sq]
    ring
  have he : (i.val:ℝ) = (m:ℝ)+1 := by exact_mod_cast (show i.val=m+1 by omega)
  have hn (j : Digit m) : j.val ≠ i.val+1 := by omega
  simp [plus,hn,he]

theorem fall_diag (j : Digit m) :
    (coherent m * (plus m)ᵀ) j j = (coherent m j j)*j.val := by
  rw [Matrix.mul_apply]
  by_cases h : j.val = 0
  · simp [transpose_apply,plus,h]
  let i : Digit m := ⟨j.val-1,by omega⟩
  have he : j.val = i.val+1 := by simp only [i]; omega
  have hs : coherent m j i = coherent m i j :=
    congrFun (congrFun (coherent_sym m).eq i) j
  rw [sum_eq_single_of_mem i (mem_univ _) (fun k _ hk => mul_eq_zero_of_right _ (by
    simp [plus,show j.val ≠ k.val+1 from fun h₁ => hk (Fin.ext (by omega))])),
    transpose_apply,hs,coherent_step he,← adjacent_balance he,coherent,Matrix.of_apply,
    ← sq,amplitude_sq]
  ring

theorem coherent_energy (m : ℕ) : (coherent m * plus m).trace = spin m := by
  have h : (coherent m * (plus m)ᵀ).trace = (coherent m * plus m).trace := by
    rw [← trace_transpose,transpose_mul,transpose_transpose,(coherent_sym m).eq,trace_mul_comm]
  have ht : (coherent m * plus m).trace + (coherent m * (plus m)ᵀ).trace =
      (coherent m).trace * ((m:ℝ)+1) := by
    rw [trace,trace,trace,sum_mul,← sum_add_distrib]
    exact sum_congr rfl fun i _ => by simp only [diag_apply,rise_diag,fall_diag]; ring
  rw [h,coherent_trace] at ht
  unfold spin; linarith

def productState (m n : ℕ) : Op m n := tensor fun _ => coherent m

theorem product_sym (m n : ℕ) : (productState m n).IsSymm := by
  rw [IsSymm,productState,tensor_transpose,(coherent_sym _).eq]

theorem product_idem (m n : ℕ) : productState m n * productState m n = productState m n := by
  rw [productState,tensor_mul,coherent_sq]

theorem product_trace (m n : ℕ) : (productState m n).trace = 1 := by
  simp only [productState,tensor_trace,coherent_trace,prod_const_one]

theorem product_hop (m : ℕ) (a : Arc n) :
    (hop m a * productState m n).trace = spin m ^ 2 := by
  rw [trace_mul_comm,productState,hop_tensor,tensor_mul,tensor_trace]
  have he (x : Site n) : (coherent m * localHop m x a).trace =
      (if src a = x then spin m else 1) * (if dst a = x then spin m else 1) := by
    by_cases hs : x = src a
    · subst x
      rw [local_src,← trace_transpose,transpose_mul,transpose_transpose,(coherent_sym m).eq,
        trace_mul_comm,coherent_energy,ite_eq_left rfl,ite_eq_right (src_ne_dst a).symm,mul_one]
    by_cases hd : x = dst a
    · subst x
      rw [local_dst,coherent_energy,ite_eq_right (src_ne_dst a),ite_eq_left rfl,one_mul]
    rw [local_away m x a hd hs,mul_one,coherent_trace,ite_eq_right (Ne.symm hs),
      ite_eq_right (Ne.symm hd),one_mul]
  simp only [he,prod_mul_distrib,Fintype.prod_ite_eq,sq]

end QXY.Rough
