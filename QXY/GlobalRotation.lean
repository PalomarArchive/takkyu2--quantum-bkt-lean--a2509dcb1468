module

public import QXY.SpinSquare

/-! Tensor product of local quarter rotations. -/

@[expose] public section
noncomputable section

open Classical Matrix Finset NormedSpace

namespace QXY

variable {m n : ℕ} {A B C D : Op m n}

def localRotation (m : ℕ) :=
  exp (rotArg • (spinOp m .up + spinOp m .down))

def rotation (m n : ℕ) := tensor (fun _ : Site n => localRotation m)

theorem rotation_inv (m n : ℕ) :
    ∃ V : COp m n, V * rotation m n = 1 ∧ rotation m n * V = 1 := by
  obtain ⟨V,hv⟩ := (Matrix.isUnit_exp (rotArg • (spinOp m .up + spinOp m .down)))
  change V.val = localRotation m at hv
  refine ⟨tensor (fun _ : Site n => V.inv),?_⟩
  simp only [rotation,← hv,tensor_mul,V.inv_val,V.val_inv,tensor_one,and_self]

theorem rotation_slot (x : Site n) {P Q : Mat (Digit m) ℂ}
    (h : localRotation m * P = Q * localRotation m) :
    rotation m n * atSlot x P = atSlot x Q * rotation m n := by
  change rotation m n * tensor (here x P) = tensor (here x Q) * rotation m n
  rw [rotation,tensor_mul,tensor_mul]
  congr 1
  funext y
  by_cases e : y = x <;> simp [here,e,h]

def Turns (A B : Op m n) : Prop :=
  rotation m n * complexify A = complexify B * rotation m n

theorem Turns.mul (h : Turns A B) (k : Turns C D) : Turns (A*C) (B*D) := by
  unfold Turns at *
  rw [map_mul,map_mul,← Matrix.mul_assoc,h,Matrix.mul_assoc,k,Matrix.mul_assoc]

theorem Turns.add (h : Turns A B) (k : Turns C D) : Turns (A+C) (B+D) := by
  unfold Turns at *
  rw [map_add,map_add,mul_add,add_mul,h,k]

theorem Turns.smul (r : ℝ) (h : Turns A B) : Turns (r • A) (r • B) := by
  unfold Turns at *
  rw [complexify_smul,complexify_smul,Matrix.mul_smul,Matrix.smul_mul,h]

theorem Turns.sum {I : Type} {f g : I → Op m n} {s : Finset I}
    (h : ∀ i ∈ s, Turns (f i) (g i)) : Turns (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  rw [Turns,map_sum,map_sum,mul_sum,sum_mul]
  exact sum_congr rfl h

theorem Turns.heat (h : Turns A B) : Turns (exp A) (exp B) := by
  rw [Turns,complexify_exp,complexify_exp]
  exact exp_pass h

theorem Turns.trace (h : Turns A B) : A.trace = B.trace := by
  obtain ⟨V,h₁,h₂⟩ := rotation_inv m n
  apply Complex.ofReal_injective
  rw [← complexify_trace,← complexify_trace,← one_mul (complexify A),← h₁,Matrix.mul_assoc,
    show rotation m n * complexify A = complexify B * rotation m n from h,← Matrix.mul_assoc,
    trace_mul_cycle,h₂,one_mul]

theorem turns_x (m : ℕ) (x : Site n) : Turns (sx m x) (sx m x) := by
  rw [Turns,sx_complex]
  exact rotation_slot x (rotation_fixed _)

theorem rotates_r (m : ℕ) (x : Site n) :
    rotation m n * complexify (sr m x) = (-Complex.I) • complexify (sz m x) * rotation m n := by
  rw [sr_complex,sz_complex,← map_smul]
  exact rotation_slot x (rotation_local m)

theorem turns_rr (m : ℕ) (x y : Site n) :
    Turns (sr m x * sr m y) (-(sz m x * sz m y)) := by
  rw [Turns,map_mul,map_neg,map_mul,← Matrix.mul_assoc,rotates_r,Matrix.mul_assoc,rotates_r,
    Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,neg_mul_neg,Complex.I_mul_I,
    neg_smul,one_smul,neg_mul,Matrix.mul_assoc]

def rotatedBond (m : ℕ) (e : Bond n) :=
  (1/2:ℝ) • (sx m (tip e) * sx m e.1 + sz m (tip e) * sz m e.1)

def rotatedK (m n : ℕ) (c : ℝ) := c • ∑ e : Bond n, rotatedBond m e

theorem turns_bond (m : ℕ) (e : Bond n) :
    Turns (hop m (e,true) + hop m (e,false)) (rotatedBond m e) := by
  rw [planar_edge,rotatedBond,sub_eq_add_neg]
  have h := (turns_rr m (tip e) e.1).smul (-1)
  simp only [neg_smul,one_smul,neg_neg] at h
  exact (((turns_x m _).mul (turns_x m _)).add h).smul _

theorem turns_evol (m n : ℕ) (c : ℝ) : Turns (evol m n c) (exp (rotatedK m n c)) := by
  rw [evol,kinetic_eq,Fintype.sum_prod_type,rotatedK]
  simp only [Fintype.sum_bool]
  exact (Turns.smul c (Turns.sum fun e _ => turns_bond m e)).heat

end QXY
