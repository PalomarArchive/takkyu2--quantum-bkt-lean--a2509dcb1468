module

public import QXY.CartHeat
import Mathlib.Tactic.Linarith

/-! Crossed correlation inequalities for any spin and any two Euclidean times. -/

@[expose] public section
noncomputable section

open Classical Matrix Finset NormedSpace

namespace QXY

variable {m n : ℕ} {c d : ℝ}

theorem kinetic_eq (m n : ℕ) (c : ℝ) :
    kinetic m n c = c • (∑ a : Arc n, hop m a) := by rw [kinetic,gen,Finset.smul_sum]

theorem kinetic_scale (m n : ℕ) (c t : ℝ) :
    t • kinetic m n c = kinetic m n (t*c) := by rw [kinetic_eq,smul_smul,kinetic_eq]

theorem evol_mul (m n : ℕ) (c d : ℝ) :
    evol m n c * evol m n d = evol m n (c+d) := by
  simp only [evol,kinetic_eq,add_smul]
  exact (Matrix.exp_add_of_commute _ _ (((Commute.refl _).smul_left _).smul_right _)).symm

theorem part_pos (m n : ℕ) (c : ℝ) : 0 < part m n c := by
  have he : part m n c = Z m n 1 c := by rw [Z,heat_eq,mul_one]; rfl
  rw [he,square_free]
  exact freeZ_pos ..

def timeTrace (c d : ℝ) (A B : Op m n) : ℝ :=
  fourTrace (evol m n c) A (evol m n d) B

theorem cart_insert (x y : Site n) (b : Bool) {M : pairedSpin m n} (h : cartGood M) :
    cartGood (sandwich (complexify (planar m x b)) (complexify (planar m y b)) M) := by
  have he : sandwich (complexify (planar m x b)) (complexify (planar m y b)) M =
      (1/2:ℂ) • (cartOp m x false b * M * cartOp m y true (!b) +
        cartOp m x true (!b) * M * cartOp m y false b) := by
    rw [sandwich_split]
    cases b
    · rw [Bool.not_false,cart_xs,cart_xs,cart_xd,cart_xd]; rfl
    · simp only [Bool.not_true,cart_rd,cart_rs, Matrix.smul_mul,Matrix.mul_smul,
        smul_smul,neg_mul,mul_neg,Complex.I_mul_I,neg_neg,one_smul]
      rfl
  rw [he]
  exact Generated.smul ⟨1/2,by norm_num,by norm_num⟩ (Generated.add
    (Generated.mul (Generated.mul (cart_op_good _ _ _ _) h) (cart_op_good _ _ _ _))
    (Generated.mul (Generated.mul (cart_op_good _ _ _ _) h) (cart_op_good _ _ _ _)))

theorem ginibre (hc : 0 ≤ c) (hd : 0 ≤ d) (m : ℕ) (x y z w : Site n) (i j : Bool) :
    timeTrace c d (planar m x i) (planar m w i) *
      timeTrace c d (planar m y j) (planar m z j) ≤
    timeTrace c d (planar m x i * planar m y j) (planar m z j * planar m w i) *
      part m n (c+d) := by
  have h := (cart_trace (Generated.mul (cart_evol hc m n)
    (cart_insert x w i (cart_insert y z j (cart_evol hd m n))))).re
  rw [sandwich_trace] at h
  simp only [fourTrace,← map_mul,complexify_trace,evol_mul,← Complex.ofReal_mul,
    ← Complex.ofReal_sub,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,Complex.re_ofNat] at h
  simp only [timeTrace,fourTrace,part]
  linarith only [h]

end QXY
