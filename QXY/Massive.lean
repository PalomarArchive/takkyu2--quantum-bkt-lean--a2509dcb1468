module

public import QXY.PairDecay
public import QXY.CurvatureDecay
public import QXY.Rate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Exponential phase and exact even-volume rates of both twist observables. -/

@[expose] public section
noncomputable section

open Classical Filter Topology

namespace QXY

variable {m n : ℕ} {J β r : ℝ} {i : Bool}

theorem G_uniform (m : ℕ) (J β : ℝ) (x : Site n) : G m J β x ≤ cap m ^ 2 := by
  have hp : 0 < Z m n J β := by rw [square_free]; exact freeZ_pos ..
  apply le_of_mul_le_mul_right _ hp
  refine (le_abs_self _).trans ?_
  rw [← Real.norm_eq_abs,← Complex.norm_real,← square_pair,square_free]
  exact pairTrace_le ..

theorem finite_tail {a d k : ℝ} (ha : 0 ≤ a) (hr : 0 < r) (h : d ≤ k) :
    a ≤ a * Real.exp (r*k) * Real.exp (-r*d) := by
  rw [mul_assoc,← Real.exp_add]
  exact le_mul_of_one_le_right ha (Real.one_le_exp_iff.mpr (by nlinarith))

theorem massive (hJ : 0 < J) (hβ : 0 < β) (hr : 0 < r) (hm : r < mass m J β i) :
    exponential m J β i r := by
  obtain ⟨k,hk⟩ := eventually_atTop.1 (scales_exist hJ hβ hr hm)
  let C₁ := pairConstant m r
  let C₂ := curvatureConstant m J β r
  let C₃ := cap m^2 * Real.exp (r*side k)
  let C₄ := 8 * tiltCost m J β * Real.exp (r*side k)
  have h₁ : 0 < C₁ := by unfold C₁ pairConstant; have := cap_pos m; positivity
  have h₂ : 0 < C₂ := by unfold C₂ curvatureConstant; have := tiltCost_pos m J β; positivity
  have h₃ : 0 < C₃ := by unfold C₃; have := cap_pos m; positivity
  have h₄ : 0 < C₄ := by unfold C₄; have := tiltCost_pos m J β; positivity
  let C := C₁+C₂+C₃+C₄
  have hC : 0 < C := by unfold C; positivity
  refine ⟨C,hC,fun n => ?_⟩
  by_cases he : k ≤ n
  · obtain ⟨l,b,s⟩ := hk n he
    exact ⟨fun x => (scale_G hJ hβ hr s x).trans
        (mul_le_mul_of_nonneg_right (show C₁ ≤ C by unfold C; linarith) (Real.exp_pos _).le),
      (scale_U hJ hβ hr s i).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (show C₂ ≤ C by unfold C; linarith) (sq_nonneg _))
        (Real.exp_pos _).le)⟩
  constructor
  · intro x
    have hx : (R x : ℝ) ≤ side k := by
      exact_mod_cast (show R x ≤ side k by have := R_size x; unfold side at *; omega)
    exact ((G_uniform m J β x).trans (finite_tail (sq_nonneg _) hr hx)).trans
      (mul_le_mul_of_nonneg_right (show C₃ ≤ C by unfold C; linarith) (Real.exp_pos _).le)
  have hs : (side n:ℝ) ≤ side k := by exact_mod_cast (show side n ≤ side k by unfold side; omega)
  have hl : 1 ≤ (side n:ℝ)^2 := one_le_pow₀ (by exact_mod_cast (show 1 ≤ side n by unfold side; omega))
  refine ((U_uniform hJ.le hβ.le m n i).trans (finite_tail
    (mul_nonneg (by norm_num) (tiltCost_pos ..).le) hr hs)).trans ?_
  exact mul_le_mul_of_nonneg_right ((show C₄ ≤ C by unfold C; linarith).trans
    (le_mul_of_one_le_right hC.le hl)) (Real.exp_pos _).le

theorem exact_rates (hJ : 0 < J) (hβ : 0 < β) (m : ℕ) (i : Bool) :
    rateLimit (fun n => D m n J β i) (mass m J β i) ∧
    rateLimit (fun n => U m n J β i) (mass m J β i) :=
  both_rates hJ hβ (fun _ => massive hJ hβ)

theorem massive_vanish (hJ : 0 < J) (hβ : 0 < β) (hm : 0 < mass m J β i) :
    Tendsto (fun n => U m n J β i) atTop (𝓝 0) := by
  obtain ⟨r,hr,hr'⟩ := exists_between hm
  exact vanishing_of_exponential hJ hβ hr (massive hJ hβ hr hr')

end QXY
