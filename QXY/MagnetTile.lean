module

public import QXY.Magnetic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Transport the exponential magnetization estimate to any prescribed subset using spatial reflections. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Rough

open Matrix NormedSpace QXY.Ray

variable {m n : ℕ} {c : ℝ}

def meter (b : Bool) (j : Digit m) : ℝ :=
  if b then Real.exp (mz j ^ 2 / (2 * cap m) - 2) else 1

def gaugeMeter (m : ℕ) (b : Bool) : Mat (Digit m) ℂ :=
  diagonal fun j => (meter b j : ℂ)

theorem meter_rev (b : Bool) (j : Digit m) : meter b j.rev = meter b j := by
  have ht : ((j.rev.val:ℝ)) + (j.val:ℝ) + 1 = m+2 := by
    exact_mod_cast (show j.rev.val + j.val + 1 = m+2 by rw [Fin.val_rev]; omega)
  have he : mz j.rev = -mz j := by unfold mz spin; linarith
  rw [meter,meter,he,neg_sq]

theorem gauge_mirror (m : ℕ) : SymTiles (gaugeMeter m) := by
  intro b i j
  by_cases h : i = j
  · subst j; simp [gaugeMeter,meter_rev]
  simp [gaugeMeter,h]

theorem gauge_tensor (f : Site n → Bool) (m : ℕ) :
    tensor (gaugeMeter m ∘ f) =
      diagonal (fun σ : State m n => ((∏ x, meter (f x) (σ x):ℝ):ℂ)) := by
  ext σ τ
  by_cases h : σ = τ
  · subst τ
    simp [gaugeMeter,tensor,Complex.ofReal_prod]
  obtain ⟨x,hx⟩ := Function.ne_iff.mp h
  rw [diagonal_apply_ne _ h,tensor,Matrix.of_apply]
  exact prod_eq_zero (mem_univ x) (by simp [gaugeMeter,hx])

theorem gauge_eval (f : Site n → Bool) (m : ℕ) (c : ℝ) :
    tiling m c (gaugeMeter m) f =
      ∑ σ, evol m n c σ σ * ∏ x, meter (f x) (σ x) := by
  rw [tiling,boxGen_square,← complexify_exp,gauge_tensor,trace,Complex.re_sum]
  refine sum_congr rfl fun σ _ => ?_
  rw [diag_apply,mul_diagonal,complexify_apply,← Complex.ofReal_mul,Complex.ofReal_re]
  rfl

theorem all_meters (σ : State m n) :
    (∏ x, meter true (σ x)) = Real.exp (field σ)/Real.exp (2*vol n) := by
  simp only [meter,ite_true,← Real.exp_sum,sum_sub_distrib,sum_const,
    card_univ,nsmul_eq_mul,← sum_div,vol,field,magnitude,mul_comm _ (2:ℝ)]
  rw [Real.exp_sub]

theorem subset_moment (hn : Even (side n)) (hc : 1 ≤ c) (m : ℕ) (S : Finset (Site n)) :
    ∑ σ, evol m n c σ σ * ∏ x ∈ S, meter true (σ x) ≤ part m n c := by
  obtain ⟨b,hb⟩ := board_square hn (show 0 ≤ c by linarith) (gauge_mirror m)
    (fun x => decide (x ∈ S))
  have he (x : Site n) (j : Digit m) : meter (decide (x ∈ S)) j =
      if x ∈ S then meter true j else 1 := by by_cases hx : x ∈ S <;> simp [meter,hx]
  rw [gauge_eval,gauge_eval] at hb
  simp only [he,prod_ite_mem,univ_inter] at hb
  refine hb.trans ?_
  cases b
  · simp only [meter,Bool.false_eq_true,ite_false,prod_const_one,mul_one]
    exact le_rfl
  simp only [all_meters,← mul_div_assoc,← sum_div]
  rw [div_le_iff₀ (Real.exp_pos _),mul_comm (part _ _ _)]
  simpa only [mul_comm (evol _ _ _ _ _)] using magnetic_moment hc m n

end QXY.Rough
