module

public import QXY.TimeSlab
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A trace bound for a product with a non-symmetric time interval. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Mark

open Filter Topology Matrix NormedSpace QXY.Ray
open scoped Matrix.Norms.Operator

variable {I : Type} [Fintype I] [DecidableEq I] {A B : Matrix I I ℝ} {r : ℝ}

theorem two_powers (A B : Matrix I I ℝ) {n k : ℕ} (hn : 0 < n) (hk : k ≤ n+n) :
    (A^k * B^(n+n-k)).trace ≤ max ((A * Aᵀ)^n).trace ((B * Bᵀ)^n).trace := by
  let s : Finset (Matrix I I ℝ) := {A,Aᵀ,B,Bᵀ}
  have hs : Board.Stable s := by
    intro a ha
    simp only [s,mem_insert,mem_singleton] at ha ⊢
    rcases ha with h|h|h|h <;> simp [h]
  have ha := Board.power (show A ∈ s by simp [s]) k
  have hb := Board.power (show B ∈ s by simp [s]) (n+n-k)
  have hw := Board.combine ha hb
  rw [Nat.add_sub_of_le hk] at hw
  obtain ⟨a,h,e⟩ := Board.maximum hs hn hw
  simp only [s,mem_insert,mem_singleton] at h
  rcases h with h|h|h|h <;> rw [h] at e
  · exact le_max_of_le_left e
  · rw [transpose_transpose,trace_switch_pow] at e
    exact le_max_of_le_left e
  · exact le_max_of_le_right e
  rw [transpose_transpose,trace_switch_pow] at e
  exact le_max_of_le_right e

def chip (A : Matrix I I ℝ) (n : ℕ) := exp (dt n • ((1/2 : ℝ) • A))

theorem chip_limit [Nonempty I] (A : Matrix I I ℝ) :
    Tendsto (fun n => ((chip A n * (chip A n)ᵀ)^n).trace) atTop (𝓝 (exp (symmPart A)).trace) := by
  have h := (continuous_id.matrix_trace.tendsto _).comp
    (product_exp ((1/2:ℝ) • A) ((1/2:ℝ) • Aᵀ))
  simpa only [Function.comp_def,chip,id,← Matrix.exp_transpose,transpose_smul,symmPart] using h

theorem chip_power (A : Matrix I I ℝ) (n k : ℕ) :
    chip A n ^ k = exp (((k:ℝ)/((n:ℝ)+n)) • A) := by
  rw [chip,← Matrix.exp_nsmul,← Nat.cast_smul_eq_nsmul ℝ,smul_smul,smul_smul,dt]
  congr 2
  rw [← two_mul,div_eq_mul_inv (k:ℝ) (2*n),_root_.mul_inv_rev]
  ring

theorem chip_pair [Nonempty I] (A B : Matrix I I ℝ) (hr : 0 ≤ r) (hr' : r ≤ 1) :
    (exp (r • A)*exp ((1-r) • B)).trace ≤
        max (exp (symmPart A)).trace (exp (symmPart B)).trace := by
  have ht : Tendsto (fun n : ℕ => (n:ℝ)+n) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add_atTop tendsto_natCast_atTop_atTop
  have hm := (tendsto_nat_floor_mul_div_atTop hr).comp ht
  have hc : Continuous (fun x : ℝ => (exp (x • A)*exp ((1-x) • B)).trace) := by
    unfold trace; simp only [diag_apply]; fun_prop
  apply le_of_tendsto_of_tendsto ((hc.tendsto r).comp hm) ((chip_limit A).max (chip_limit B))
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  let k := ⌊r*((n:ℝ)+n)⌋₊
  have hk : k ≤ n+n := by
    have h : (k:ℝ) ≤ (n:ℝ)+n :=
      (Nat.floor_le (mul_nonneg hr (by positivity))).trans
        (mul_le_of_le_one_left (by positivity) hr')
    exact_mod_cast h
  have hp := two_powers (chip A n) (chip B n) hn hk
  rw [chip_power,chip_power,Nat.cast_sub hk,Nat.cast_add,sub_div,div_self (by positivity)] at hp
  exact hp

end QXY.Mark
