module

public import QXY.Alphabet
public import QXY.Labels
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Scaled oscillator actions at a local ceiling. The final insertion can be diagonal. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Bose

open Matrix QXY.Ray

variable {m n ν : ℕ}

abbrev Shot (n : ℕ) := Option (Site n × Site n)

def endOp (m ν : ℕ) : Shot n → Op m n
  | none => 1
  | some (x,y) => (ν:ℝ)⁻¹ • move m x y

def kick (x : Site n) : Shot n → ℝ
  | none => 0
  | some (u,w) => bit (x = w) - bit (x = u)

def lam (m ν : ℕ) (v : ℝ) :=
  if v ≤ (m:ℝ)+1 then (Real.sqrt ν)⁻¹ * Real.sqrt v else 0

theorem lam_nn (m ν : ℕ) (v : ℝ) : 0 ≤ lam m ν v := by
  rw [lam]; split <;> positivity

def tipFactor (m ν : ℕ) (x : Site n) (q : Shot n) (v : ℝ) : ℝ :=
  match q with
  | none => 1
  | some (u,w) =>
    (if x = u then lam m ν v else 1) *
    (if x = w then lam m ν (v + 1 - bit (x = u)) else 1)

theorem tip_nn (m ν : ℕ) (x : Site n) (q : Shot n) (v : ℝ) : 0 ≤ tipFactor m ν x q v := by
  rcases q with _|⟨u,w⟩
  · exact zero_le_one
  rw [tipFactor]
  exact mul_nonneg (by split; exact lam_nn ..; exact zero_le_one)
    (by split; exact lam_nn ..; exact zero_le_one)

def matrixUnit (m ν : ℕ) : LocalOp m := (Real.sqrt ν)⁻¹ • bo m

def endUnit (m ν : ℕ) (x : Site n) : Shot n → LocalOp m
  | none => 1
  | some (u,w) => here u (matrixUnit m ν) x * here w (matrixUnit m ν)ᵀ x

theorem here_scale (x : Site n) (D : LocalOp m) (t : ℝ) :
    tensor (here x (t • D)) = t • tensor (here x D) := by
  ext σ τ
  rw [Matrix.smul_apply,tensor_here,tensor_here,Matrix.smul_apply]
  split <;> simp

theorem endOp_tensor (m ν : ℕ) (q : Shot n) :
    endOp m ν q = tensor (fun x => endUnit m ν x q) := by
  rcases q with _|⟨x,y⟩
  · exact tensor_one.symm
  rw [endOp,move,create_tensor,destroy_tensor]
  simp only [endUnit,matrixUnit,transpose_smul,← tensor_mul,here_scale,Matrix.smul_mul,
    Matrix.mul_smul,smul_smul,← mul_inv,Real.mul_self_sqrt (Nat.cast_nonneg _)]

theorem endOp_nn (m ν : ℕ) (q : Shot n) : PositiveEntries (endOp m ν q) := by
  rcases q with _|⟨x,y⟩
  · exact positive_one
  intro σ τ
  rw [endOp,Matrix.smul_apply,smul_eq_mul]
  exact mul_nonneg (by positivity) (move_nn _ _ _ _ _)

theorem digit_le (r : Digit m) : (r.val:ℝ) ≤ m+1 := by exact_mod_cast Nat.le_of_lt_succ r.isLt

theorem rise_action (ν : ℕ) (r : Digit m) (g : ℝ → ℝ) :
    ∑ u : Digit m, matrixUnit m ν r u * g u.val =
      lam m ν r.val * g ((r.val:ℝ)-1) := by
  rw [lam,ite_eq_left (digit_le _)]
  by_cases hr : r.val = 0
  · simp [matrixUnit,bo,hr]
  let t : Digit m := ⟨r.val-1,by have := r.isLt; omega⟩
  have ht : r.val = t.val+1 := by simp only [t]; omega
  rw [sum_eq_single_of_mem t (mem_univ _) (fun b _ hb => by
    simp [matrixUnit,bo,show r.val ≠ b.val + 1 by intro he; exact hb (Fin.ext (by omega))])]
  rw [matrixUnit,Matrix.smul_apply,bo,Matrix.of_apply,ite_eq_left ht,smul_eq_mul]
  have he : (r.val:ℝ) = (t.val:ℝ)+1 := by exact_mod_cast ht
  rw [he,add_sub_cancel_right]

theorem fall_action (ν : ℕ) (r : Digit m) (g : ℝ → ℝ) :
    ∑ u : Digit m, (matrixUnit m ν)ᵀ r u * g u.val =
      lam m ν ((r.val:ℝ)+1) * g ((r.val:ℝ)+1) := by
  by_cases hr : r.val+1 < m+2
  · let t : Digit m := ⟨r.val+1,hr⟩
    rw [sum_eq_single_of_mem t (mem_univ _) (fun b _ hb => by
      simp [matrixUnit,bo,show b.val ≠ r.val + 1 by intro he; exact hb (Fin.ext he)])]
    rw [lam,ite_eq_left (by exact_mod_cast Nat.le_of_lt_succ hr)]
    simp [t,matrixUnit,bo]
  have hr' : (m:ℝ)+1 < (r.val:ℝ)+1 := by exact_mod_cast (show m+1 < r.val+1 by omega)
  have he (b : Digit m) : b.val ≠ r.val+1 := by have := b.isLt; omega
  simp [matrixUnit,bo,he,lam,not_le.mpr hr']

end QXY.Bose
