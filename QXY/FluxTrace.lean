module

public import QXY.TransferStar
import Mathlib.Tactic.Linarith

/-! Flux expansion of the finite transfer trace. The phase is on the last cut. -/

@[expose] public section
noncomputable section

open Classical Matrix Finset Filter Topology

namespace QXY

variable {D : Type} [Fintype D] [DecidableEq D] {m n p k : ℕ} {c : ℝ}

theorem product_last (A B : Mat D ℂ) (f : Coord n → Mat D ℂ)
    (h : ∀ x, f x = if lastCoord x then A*B else A) :
    cycleProd f = A ^ side n * B := by
  rw [cycleProd,List.ofFn_succ',List.concat_eq_append,List.prod_append,List.prod_singleton]
  have he : (fun i : Fin (n+3) => (f ∘ zIndex n) i.castSucc) = fun _ => A := by
    funext i
    rw [Function.comp_apply,h,ite_eq_right]
    simp only [lastCoord,decide_eq_true_eq,zIndex_val,Fin.val_castSucc, side]
    omega
  rw [he,List.ofFn_const,List.prod_replicate,Function.comp_apply,h,
    ite_eq_left (by simp [lastCoord,side]),← mul_assoc]
  exact congrArg (· * B) (pow_succ A (n+3)).symm

theorem seam_trace (n : ℕ) (u : ℝ) (A : Mat (Record p k) ℂ) :
    (cycleProd (n := n) (fun x => seamColumn u x A)).trace =
      ∑ s, (A^side n) s s * phase u (flow s) := by
  rw [product_last A (diagonal fun s => phase u (flow s))]
  · exact sum_congr rfl fun s _ => Matrix.mul_diagonal _ _ _ _
  intro x
  ext s t
  cases h : lastCoord x <;> simp [seamColumn,vAngles,h,phase,mul_diagonal,mul_comm]

def fluxWeight (m p k : ℕ) (c : ℝ) (N : ℕ) (s : Record p k) :=
  ((TM m p k c 0 ^ N) s s).re

omit [Fintype D] [DecidableEq D] in
theorem hermitian_diag_im {A : Mat D ℂ} (h : A.IsHermitian) (s : D) : (A s s).im = 0 := by
  have e := congrArg Complex.im (h.apply s s)
  simp at e
  linarith

theorem flux_limit (hc : 0 ≤ c) (m n p : ℕ) (u : ℝ) :
    Tendsto (fun k => ∑ s : Record p k, fluxWeight m p k c (side n) s * Real.cos (u * flow s))
      atTop (𝓝 (boxZ m c n p u 0)) := by
  have ht := Complex.continuous_re.continuousAt.tendsto.comp (transfer_limit hc m n p u 0)
  refine ht.congr' (Eventually.of_forall fun k => ?_)
  simp only [Function.comp_apply,seam_trace,Complex.re_sum,Complex.mul_re,
    hermitian_diag_im ((tm_star m p k c 0).pow (side n)),zero_mul,sub_zero,phase_re,fluxWeight]

def miss (z : ℤ) := 1 - Real.cos (Real.pi/2 * z)

theorem miss_nn (z : ℤ) : 0 ≤ miss z := sub_nonneg.mpr (Real.cos_le_one _)
@[simp] theorem miss_zero : miss 0 = 0 := by simp [miss]
@[simp] theorem miss_neg (z : ℤ) : miss (-z) = miss z := by simp [miss]

theorem miss_gap (z : ℤ) : miss z = 0 ∨ 1 ≤ miss z := by
  let a := Real.pi/2 * (z:ℝ)
  have he : 2 * a = z * Real.pi := by unfold a; ring
  have h := Real.sin_sq_add_cos_sq (2*a)
  rw [he, Real.sin_int_mul_pi, ← he, Real.cos_two_mul] at h
  have h₁ : (2 * Real.cos a ^ 2 - 1)^2 = 1 := by linarith
  rcases sq_eq_one_iff.mp h₁ with e|e
  · have h₂ : Real.cos a ^ 2 = 1 := by linarith
    change 1 - Real.cos a = 0 ∨ 1 ≤ 1 - Real.cos a
    rcases sq_eq_one_iff.mp h₂ with g|g <;> simp [g]
  · right
    change 1 ≤ 1 - Real.cos a
    nlinarith

def fluxLoss (m p k : ℕ) (c : ℝ) (N : ℕ) := ∑ s, fluxWeight m p k c N s * miss (flow s)

theorem fluxLoss_limit (hc : 0 ≤ c) (m n p : ℕ) :
    Tendsto (fun k => fluxLoss m p k c (side n))
      atTop (𝓝 (freeZ m c n p - boxZ m c n p (Real.pi/2) 0)) := by
  simpa only [fluxLoss,miss,mul_sub,mul_one,sum_sub_distrib,zero_mul,Real.cos_zero,freeZ]
    using (flux_limit hc m n p 0).sub (flux_limit hc m n p (Real.pi/2))

end QXY
