module

public import QXY.Cartesian
import Mathlib.Tactic.Module

/-! The doubled Euclidean evolution is in the Cartesian cone. -/

@[expose] public section
noncomputable section

open Classical Matrix Finset NormedSpace

namespace QXY

variable {m n : ℕ} {c : ℝ}

def kinetic (m n : ℕ) (c : ℝ) := gen m n (fun _ => c)
def evol (m n : ℕ) (c : ℝ) := exp (kinetic m n c)
def part (m n : ℕ) (c : ℝ) := (evol m n c).trace

theorem complexify_smul {D : Type} [Fintype D] [DecidableEq D] (r : ℝ) (A : Mat D ℝ) :
    complexify (r • A) = (r:ℂ) • complexify A := by
  ext i j
  simp [complexify_apply]

theorem sumOp_smul (r : ℝ) (A : Op m n) : sumOp (r • A) = (r:ℂ) • sumOp A := by
  rw [sumOp,sumOp,complexify_smul,map_smul,map_smul,smul_add]

theorem sumOp_sub (A B : Op m n) : sumOp (A-B) = sumOp A - sumOp B := by
  simp only [sumOp,map_sub]; abel

theorem sumOp_mul (A B : Op m n) :
    sumOp (A*B) = (1/2:ℂ) • (sumOp A * sumOp B + difOp A * difOp B) := by
  simp only [sumOp,difOp,map_mul,add_mul,mul_add,sub_mul,mul_sub]
  module

theorem sumOp_x (m : ℕ) (x y : Site n) : cartGood (sumOp (sx m x * sx m y)) := by
  rw [sumOp_mul,← cart_xs,← cart_xs,← cart_xd,← cart_xd]
  exact Generated.smul ⟨1/2,by norm_num,by norm_num⟩ (Generated.add
    (Generated.mul (cart_op_good _ _ _ _) (cart_op_good _ _ _ _))
    (Generated.mul (cart_op_good _ _ _ _) (cart_op_good _ _ _ _)))

theorem sumOp_r (m : ℕ) (x y : Site n) : cartGood (-sumOp (sr m x * sr m y)) := by
  have he : -sumOp (sr m x * sr m y) = (1/2:ℂ) •
      (cartOp m x false true * cartOp m y false true +
        cartOp m x true false * cartOp m y true false) := by
    rw [sumOp_mul,cart_rs,cart_rs,cart_rd,cart_rd]
    simp only [Matrix.smul_mul, Matrix.mul_smul,smul_smul,neg_mul_neg,Complex.I_mul_I,
      neg_smul,one_smul,← neg_add,smul_neg]
  rw [he]
  exact Generated.smul ⟨1/2,by norm_num,by norm_num⟩ (Generated.add
    (Generated.mul (cart_op_good _ _ _ _) (cart_op_good _ _ _ _))
    (Generated.mul (cart_op_good _ _ _ _) (cart_op_good _ _ _ _)))

theorem sumOp_bond (m : ℕ) (e : Bond n) :
    cartGood (sumOp (hop m (e,true) + hop m (e,false))) := by
  rw [planar_edge,sumOp_smul,sumOp_sub,sub_eq_add_neg]
  exact Generated.smul ⟨1/2,by norm_num,rfl⟩
    (Generated.add (sumOp_x _ _ _) (sumOp_r _ _ _))

theorem sumOp_kinetic (hc : 0 ≤ c) (m n : ℕ) : cartGood (sumOp (kinetic m n c)) := by
  have he : sumOp (kinetic m n c) =
      (c:ℂ) • ∑ e : Bond n, sumOp (hop m (e,true) + hop m (e,false)) := by
    rw [kinetic,gen,Fintype.sum_prod_type]
    simp only [← Finset.smul_sum,Fintype.sum_bool,sumOp_smul]
    congr 1
    simp only [sumOp,map_sum]
    rw [sum_add_distrib]
  rw [he]
  exact Generated.smul ⟨c,hc,rfl⟩ (Generated.sum fun e _ => sumOp_bond m e)

theorem cart_evol (hc : 0 ≤ c) (m n : ℕ) :
    cartGood (copies (complexify (evol m n c)) (complexify (evol m n c))) := by
  rw [evol,complexify_exp,copies_exp]
  exact Generated.expPos (sumOp_kinetic hc m n)

end QXY
