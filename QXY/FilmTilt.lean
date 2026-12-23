module

public import QXY.FilmWeights
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Logarithmic convexity transfers a single exponential moment test to every smaller tilt. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Mosaic

open QXY.Ray QXY.Pulse Real

variable {a b c d k l n i j r s : ℕ} {x y z t h u v q : ℝ}
variable {A B : List Dot} {o : Dot} {f g : Dot → ℝ}

open QXY.Pulse

theorem interpolate (hu : 0 < u) (hv : |v| ≤ u) (d q : ℝ) :
    exp (v^2*(d-q)) ≤ (1-v^2/u^2)*1+(v^2/u^2)*exp (u^2*(d-q)) := by
  have h : v^2 ≤ u^2 := by rw [← sq_abs v]; exact pow_le_pow_left₀ (abs_nonneg _) hv _
  have hh : v^2/u^2 ≤ 1 := (div_le_one (by positivity)).mpr h
  have he := convexOn_exp.2 (Set.mem_univ 0) (Set.mem_univ (u^2*(d-q)))
    (sub_nonneg.mpr hh) (by positivity : 0 ≤ v^2/u^2) (sub_add_cancel ..)
  simp only [smul_eq_mul,exp_zero,mul_zero,zero_add,← mul_assoc,div_mul_cancel₀ _ (by positivity : u^2 ≠ 0)] at he
  exact he

variable {K : Type} [Fintype K] {P : Pixel K}

theorem moment_test (P : Pixel K) (x q h : ℝ) :
    P.moment x h ≤ exp (h^2*q) * P.weight x ↔
    (∑ k, exp (h^2*(P.δ k-q))*P.cell x k) ≤ P.weight x := by
  rw [← div_le_iff₀' (exp_pos _),Pixel.moment,sum_div]
  have he (k : K) : exp (h^2*P.δ k) * P.cell x k / exp (h^2*q) =
      exp (h^2*(P.δ k-q))*P.cell x k := by
    rw [mul_sub,exp_sub,div_mul_eq_mul_div]
  simp only [he]

theorem all_tilts (hu : 0 < u)
    (ht : ∀ x, P.moment x u ≤ exp (u^2*q)*P.weight x) : P.Controls u q := by
  intro x v hv
  rw [moment_test]
  have hh := (moment_test P x q u).mp (ht x)
  have hg := sum_le_sum (s:=univ) fun i _ =>
    mul_le_mul_of_nonneg_right (interpolate hu hv (P.δ i) q) (P.cell_nn x i)
  refine hg.trans ?_
  simp only [add_mul,mul_one,mul_assoc, sum_add_distrib,← mul_sum]
  unfold Pixel.weight at *
  linarith only [mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ v^2/u^2)]

end QXY.Mosaic
