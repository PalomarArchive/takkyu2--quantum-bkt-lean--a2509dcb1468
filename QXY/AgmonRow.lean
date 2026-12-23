module

public import QXY.Polarization
public import QXY.Barrier
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Quadratic loss in each row of the thermally tilted generator. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Rough

open Matrix QXY.Ray

variable {m n : ℕ}

theorem pair_loss (x y : Site n) (hxy : y ≠ x) (σ : State m n) :
    boost (pair m x y) field σ ≤ rowLoss σ x y := by
  unfold boost pair lower
  simp only [Matrix.mul_apply,transpose_apply,sum_mul]
  rw [sum_comm]
  have hu (ρ : State m n) (h : (∑ τ, raise m x σ ρ * raise m y τ ρ *
      Real.cosh ((field σ-field τ)/2)) ≠ 0) : raise m x σ ρ ≠ 0 := by
    intro he
    exact h (by simp [he])
  refine unique_sum_le (loss_nn ..) (fun ρ ρ' a b => raise_sameRow (hu ρ a) (hu ρ' b))
    fun ρ => ?_
  have hv (τ : State m n) (h : raise m x σ ρ * raise m y τ ρ *
      Real.cosh ((field σ-field τ)/2) ≠ 0) : raise m y τ ρ ≠ 0 :=
    fun he => h (by simp [he])
  refine unique_sum_le (loss_nn ..) (fun τ τ' a b => raise_sameCol (hv τ a) (hv τ' b))
    fun τ => ?_
  by_cases hx : raise m x σ ρ = 0
  · rw [hx,zero_mul,zero_mul]; exact loss_nn ..
  by_cases hy : raise m y τ ρ = 0
  · rw [hy,mul_zero,zero_mul]; exact loss_nn ..
  exact pair_boost hxy hx hy

theorem cost_ends (σ : State m n) (e : Bond n) :
    (∑ i : Bool, rowLoss σ (dst (e,i)) (src (e,i))) ≤
      2*cap m^2 - ((mz (σ e.1))^2+(mz (σ (tip e)))^2)/2 := by
  simp only [Fintype.sum_bool,rowLoss,src,dst,Bool.false_eq_true,ite_false,ite_true]
  linarith

theorem end_total (σ : State m n) (i : Bool) :
    (∑ x : Site n, (2*cap m^2 - ((mz (σ x))^2+(mz (σ (tip (x,i))))^2)/2)) =
      2*cap m^2*vol n - magnitude σ := by
  have ht := Equiv.sum_comp (Equiv.addRight (step (n:=n) i)) (fun x => mz (σ x)^2)
  simp only [Equiv.coe_addRight] at ht
  rw [sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,← sum_div,sum_add_distrib]
  simp only [tip,ht,vol,magnitude]
  ring

theorem total_loss (σ : State m n) :
    (∑ a, rowLoss σ (dst a) (src a)) ≤ 4*cap m^2*vol n - 2*magnitude σ := by
  rw [Fintype.sum_prod_type]
  refine (sum_le_sum fun e _ => cost_ends σ e).trans_eq ?_
  rw [Fintype.sum_prod_type,sum_comm,Fintype.sum_bool,end_total,end_total]
  ring

theorem boost_loss (σ : State m n) :
    boost (kinetic m n 1) field σ ≤ 4*cap m^2*vol n - 2*magnitude σ := by
  rw [kinetic_eq,one_smul,boost]
  simp only [Matrix.sum_apply,sum_mul]
  rw [sum_comm]
  exact (sum_le_sum fun a _ => pair_loss (dst a) (src a) (src_ne_dst a) σ).trans (total_loss σ)

end QXY.Rough
