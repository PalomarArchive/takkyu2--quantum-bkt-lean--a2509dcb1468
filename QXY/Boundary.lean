module

public import QXY.Spatial
import Mathlib.Tactic.NoncommRing

/-! The commutator with a local charge is the oriented boundary current. -/

@[expose] public section
noncomputable section

open Classical Matrix Finset NormedSpace

namespace QXY

variable {n m : ℕ}

def chargeOp (m : ℕ) (f : Site n → ℝ) : Op m n := diagonal (charge f)
def commOp {I : Type} [Fintype I] (Q A : Mat I ℝ) := Q*A - A*Q

theorem charge_comm {f : Site n → ℝ} {A : Op m n} {p : ℝ}
    (h : Shift (charge f) A p) : commOp (chargeOp m f) A = p • A := by
  ext i j
  rw [commOp,chargeOp,Matrix.sub_apply,diagonal_mul,mul_diagonal,Matrix.smul_apply,smul_eq_mul]
  by_cases he : A i j = 0
  · simp [he]
  rw [← h i j he]; ring

theorem comm_x (m : ℕ) (f : Site n → ℝ) (x : Site n) :
    commOp (chargeOp m f) (sx m x) = f x • sr m x := by
  have hu := charge_comm (raise_shift m f x)
  have hd := charge_comm (raise_shift m f x).transpose
  rw [sx,sr,smul_sub,← hu,show f x • lower m x = -commOp (chargeOp m f) (lower m x)
    by rw [show commOp _ (lower m x) = _ from hd,neg_smul,neg_neg]; rfl]
  simp only [commOp,mul_add,add_mul]
  abel

theorem comm_r (m : ℕ) (f : Site n → ℝ) (x : Site n) :
    commOp (chargeOp m f) (sr m x) = f x • sx m x := by
  have hu := charge_comm (raise_shift m f x)
  have hd : commOp (chargeOp m f) (lower m x) = -f x • lower m x :=
    charge_comm (raise_shift m f x).transpose
  rw [sr,sx,smul_add,← hu,show f x • lower m x = -commOp (chargeOp m f) (lower m x)
    by rw [hd,neg_smul,neg_neg]]
  simp only [commOp,mul_sub,sub_mul]
  abel

theorem comm_product {I : Type} [Fintype I] (Q A B : Mat I ℝ) :
    commOp Q (A*B) = commOp Q A * B + A * commOp Q B := by
  unfold commOp
  noncomm_ring

theorem comm_gen (m : ℕ) (f : Site n → ℝ) (w : Arc n → ℝ) :
    commOp (chargeOp m f) (gen m n w) = gen m n (fun a => w a * gradient f a) := by
  rw [gen,gen,commOp,Finset.mul_sum,Finset.sum_mul,← sum_sub_distrib]
  refine sum_congr rfl fun a _ => ?_
  rw [Matrix.mul_smul,Matrix.smul_mul,← smul_sub,← smul_smul,← charge_comm (hop_shift m f a)]
  rfl

def bondGrad (f : Site n → ℝ) (e : Bond n) := f (tip e) - f e.1

def force (m : ℕ) (c : ℝ) (g : Bond n → ℝ) :=
  c • ∑ e, g e • current m (tip e) e.1

def directed (g : Bond n → ℝ) (a : Arc n) := if a.2 then -g a.1 else g a.1

theorem force_gen (m : ℕ) (c : ℝ) (g : Bond n → ℝ) :
    gen m n (fun a => c * directed g a) = force m c g := by
  rw [gen,Fintype.sum_prod_type,force,Finset.smul_sum]
  refine sum_congr rfl fun e _ => ?_
  simp only [Fintype.sum_bool,directed,Bool.false_eq_true,ite_true,ite_false,hop,dst,src,
    current,smul_sub,smul_smul,mul_neg,neg_smul]
  abel

theorem comm_kinetic (m : ℕ) (f : Site n → ℝ) (c : ℝ) :
    commOp (chargeOp m f) (kinetic m n c) = force m c (bondGrad f) := by
  rw [kinetic,comm_gen,← force_gen]
  have he : gradient f = directed (bondGrad f) := by
    funext ⟨e,b⟩
    cases b <;> simp [gradient,directed,bondGrad,src,dst]
  rw [he]

end QXY
