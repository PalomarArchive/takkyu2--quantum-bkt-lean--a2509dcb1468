module

public import QXY.SpectrumLaw
public import QXY.Weights
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Tensor products of finite one-dimensional Gaussian mixtures. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Pulse

open QXY.Ray QXY.Rough Real
variable {I K : Type} [Fintype I] [DecidableEq I] [Fintype K] {d : ℕ}

structure Pixel (K : Type) where
  δ : K → ℝ
  v : K → ℝ
  a : K → ℝ
  nn : ∀ k, 0 ≤ a k
  nz : ∃ k, 0 < a k
  pos : ∀ k, 0 < δ k

namespace Pixel

variable (P : Pixel K) {h p : ℝ}

def cell (x : ℝ) (k : K) := P.a k * Real.exp (-(P.δ k)*(x-P.v k)^2)
def weight (x : ℝ) := ∑ k, P.cell x k
def moment (x h : ℝ) := ∑ k, Real.exp (h^2*P.δ k)*P.cell x k

omit [Fintype K] in
theorem cell_nn (x : ℝ) (k : K) : 0 ≤ P.cell x k :=
  mul_nonneg (P.nn k) (Real.exp_pos _).le

theorem weight_pos (x : ℝ) : 0 < P.weight x := by
  obtain ⟨k,hk⟩ := P.nz
  exact sum_pos' (fun _ _ => P.cell_nn ..) ⟨k,mem_univ _,mul_pos hk (Real.exp_pos _)⟩

theorem moment_nn (x h : ℝ) : 0 ≤ P.moment x h :=
  sum_nonneg fun _ _ => mul_nonneg (Real.exp_pos _).le (P.cell_nn ..)

def tensor (I : Type) [Fintype I] [DecidableEq I] : Spectrum I (I → K) where
  δ j i := P.δ (j i)
  v j i := P.v (j i)
  a j := ∏ i, P.a (j i)
  nn j := prod_nonneg fun _ _ => P.nn _
  nz := by
    obtain ⟨k,hk⟩ := P.nz
    exact ⟨fun _ => k,prod_pos fun _ _ => hk⟩
  pos j i := P.pos _

theorem tensor_cell (j : I → K) (x : I → ℝ) :
    (P.tensor I).a j * bell ((P.tensor I).δ j) ((P.tensor I).v j) x = ∏ i, P.cell (x i) (j i) := by
  simp only [tensor,cell,bell,measure,Pi.sub_apply,← sum_neg_distrib,Real.exp_sum,
    neg_mul,prod_mul_distrib]

theorem tensor_eq (x : I → ℝ) : (P.tensor I).w x = ∏ i, P.weight (x i) := by
  simp only [Spectrum.w,tensor_cell]
  have he := series_product (D := fun _ : I => K) (w := fun i k => P.cell (x i) k)
    (v := fun i => P.weight (x i)) (fun _ => hasSum_fintype _) (fun _ _ => P.cell_nn ..)
  rw [← he.tsum_eq,tsum_fintype]

theorem tensor_moment (x t : I → ℝ) (b : ℝ) :
    (∑ j, Real.exp (b^2 * measure ((P.tensor I).δ j) t) *
      ((P.tensor I).a j * bell ((P.tensor I).δ j) ((P.tensor I).v j) x)) =
      ∏ i, P.moment (x i) (b*t i) := by
  have he := series_product (D := fun _ : I => K)
    (w := fun i k => Real.exp ((b*t i)^2*P.δ k)*P.cell (x i) k)
    (v := fun i => P.moment (x i) (b*t i)) (fun _ => hasSum_fintype _)
    (fun _ _ => mul_nonneg (Real.exp_pos _).le (P.cell_nn ..))
  rw [← he.tsum_eq,tsum_fintype]
  refine sum_congr rfl fun j _ => ?_
  rw [tensor_cell,prod_mul_distrib,← Real.exp_sum,measure,mul_sum]
  congr 2
  exact sum_congr rfl fun i _ => by simp only [tensor]; ring

end Pixel

end QXY.Pulse
