module

public import QXY.HS
public import QXY.Network
import Mathlib.Tactic.Linarith

/-! Trace bounds for local spin insertions on general finite graphs. -/

@[expose] public section
noncomputable section

open Classical Matrix Finset NormedSpace

namespace QXY

variable {D X : Type} [Fintype D] [DecidableEq D] [Fintype X] [DecidableEq X]

theorem hs_diagonal {A : Mat D ℂ} {f : D → ℝ} {a : ℝ}
    (he : Aᴴ * A = diagonal (fun i => (f i:ℂ))) (hf : ∀ i, f i ≤ a^2) : HBound A a := by
  intro B
  rw [hs_trace,conjTranspose_mul,← Matrix.mul_assoc,trace_mul_cycle,
    ← Matrix.mul_assoc,he]
  simp only [trace,Complex.re_sum,diag_apply,Matrix.mul_assoc,diagonal_mul,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,hs,Finset.mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [Matrix.mul_apply,Complex.re_sum,mul_sum]
  refine sum_le_sum fun j _ => ?_
  rw [conjTranspose_apply,Complex.star_def,Complex.mul_conj',← Complex.ofReal_pow,Complex.ofReal_re]
  exact mul_le_mul_of_nonneg_right (hf _) (sq_nonneg _)

theorem slot_diagonal (x : X) (f : D → ℂ) :
    atSlot x (diagonal f) = diagonal (fun σ => f (σ x)) := by
  ext σ τ
  rw [slot_apply,diagonal_apply,diagonal_apply]
  by_cases he : σ = τ
  · subst τ; simp
  rw [ite_eq_right he]
  split
  · rename_i h
    apply ite_eq_right
    intro e
    apply he
    funext y
    by_cases hy : y = x
    · rw [hy,e]
    · exact h y hy
  · rfl

theorem spin_hbound (m : ℕ) (x : X) (b : Bool) : HBound (siteSpin m x b) (cap m) := by
  cases b
  · apply hs_diagonal (f := fun σ => ((σ x).val + 1 : ℝ) * (m + 1 - (σ x).val))
    · rw [siteSpin_adjoint,siteSpin,siteSpin,← map_mul]
      change atSlot x ((ladderC m)ᵀ * ladderC m) = _
      rw [ladderC_mp,slot_diagonal]
      push_cast
      rfl
    intro σ
    unfold cap spin
    nlinarith [sq_nonneg ((m:ℝ)/2 - (σ x).val)]
  · apply hs_diagonal (f := fun σ => ((σ x).val : ℝ) * (m + 2 - (σ x).val))
    · rw [siteSpin_adjoint,siteSpin,siteSpin,← map_mul]
      change atSlot x (ladderC m * (ladderC m)ᵀ) = _
      rw [ladderC_pm,slot_diagonal]
      push_cast
      rfl
    intro σ
    unfold cap spin
    nlinarith [sq_nonneg ((m:ℝ)/2 + 1 - (σ x).val)]

theorem half_heat {A : Mat D ℂ} (h : A.IsHermitian) :
    ∃ B : Mat D ℂ, B.IsHermitian ∧ exp A = B * B := by
  let T := (1 / 2 : ℂ) • A
  have ht : T.IsHermitian := h.smul (by simp [IsSelfAdjoint])
  have he : T + T = A := by
    unfold T
    rw [← add_smul, show (1 / 2 : ℂ) + 1 / 2 = 1 by ring, one_smul]
  exact ⟨exp T,ht.exp,by rw [← Matrix.exp_add_of_commute _ _ (Commute.refl _),he]⟩

theorem thermal_hbound {A B : Mat D ℂ} {a : ℝ} (ha : A.IsHermitian)
    (hp : 0 ≤ a) (hb : HBound B a) :
    ‖(exp A * B).trace‖ ≤ a * (exp A).trace.re := by
  obtain ⟨C,hc,he⟩ := half_heat ha
  have hx : (C*C).trace.re = hs C := by rw [hs_trace,hc.eq]
  rw [he,hx]
  apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (mul_nonneg hp (hs_nn _))
  rw [trace_mul_cycle,mul_pow,sq (hs _),← mul_assoc]
  exact (trace_cs _ _).trans (mul_le_mul_of_nonneg_right (hb _) (hs_nn _))

end QXY
