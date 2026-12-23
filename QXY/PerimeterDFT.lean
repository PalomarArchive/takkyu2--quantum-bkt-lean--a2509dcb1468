module

public import QXY.Curl
public import Mathlib.Analysis.Fourier.ZMod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The real Parseval identity and a forward difference on a finite cycle. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Rings

open QXY.Ray

open Complex ZMod AddChar

variable {N : ℕ} [NeZero N]

def modes (x : ZMod N → ℝ) := dft (fun j => (x j : ℂ))

theorem modes_formula (x : ZMod N → ℝ) (k : ZMod N) :
    modes x k = ∑ j, stdAddChar (-(j * k)) * x j := by
  simp only [modes,dft_apply,smul_eq_mul]

theorem adjoint_mode (x : ZMod N → ℝ) (k : ZMod N) :
    (starRingEnd ℂ) (modes x k) = modes x (-k) := by
  rw [modes_formula,modes_formula,map_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [map_mul,conj_ofReal,stdAddChar_apply,← Circle.coe_inv_eq_conj,
    mul_neg,neg_neg,← map_neg_eq_inv,neg_neg,stdAddChar_apply]

theorem mode_parseval (x : ZMod N → ℝ) :
    ∑ k, normSq (modes x k) = (N:ℝ)*∑ j, (x j)^2 := by
  apply Complex.ofReal_injective
  rw [ofReal_sum,ofReal_mul,ofReal_sum]
  simp only [normSq_eq_conj_mul_self,adjoint_mode,ofReal_natCast,ofReal_pow]
  have hs (k : ZMod N) :
      modes x (-k) * modes x k =
        ∑ j, (x j:ℂ) * (stdAddChar (-(k * (-j))) * modes x k) := by
    rw [modes_formula,sum_mul]
    refine sum_congr rfl fun j _ => ?_
    rw [mul_neg,mul_neg,mul_comm j k]
    ring
  simp_rw [hs]
  rw [sum_comm,mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [← mul_sum]
  have hd := congrFun (dft_dft (fun j => (x j : ℂ))) (-j)
  rw [dft_apply,neg_neg] at hd
  simp only [smul_eq_mul] at hd
  unfold modes
  rw [hd]
  ring

def advance (x : ZMod N → ℝ) (i : ZMod N) := x (i+1)-x i

theorem mode_step (x : ZMod N → ℝ) (k : ZMod N) :
    modes (advance x) k = (stdAddChar k-1)*modes x k := by
  rw [modes_formula,modes_formula,sub_mul,one_mul,mul_sum]
  simp only [advance,ofReal_sub,mul_sub,sum_sub_distrib]
  congr 1
  refine Fintype.sum_equiv (Equiv.addRight (1:ZMod N)) _ _ fun j => ?_
  simp only [Equiv.coe_addRight,← mul_assoc,← map_add_eq_mul]
  ring_nf

end QXY.Rings
