module

public import QXY.PhaseBalance
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A uniform lower bound on log curvature implies the two one-dimensional shift bounds. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Ray

def rare : ℝ := (2^520 : ℝ)⁻¹
def cushion : ℝ := 1 - rare/2
def softness : ℝ := rare/1000000

theorem rare_pos : 0 < rare := by unfold rare; positivity
theorem rare_small : rare ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
theorem cushion_pos : 0 < cushion := by unfold cushion; linarith [rare_small]
theorem cushion_sq : 1-rare ≤ cushion*cushion := by
  unfold cushion
  nlinarith [sq_nonneg rare]
theorem cushion_big : 1 ≤ 2*cushion := by unfold cushion; linarith [rare_small]
theorem soft_pos : 0 < softness := div_pos rare_pos (by norm_num)

variable {I : Type} [Fintype I]

def energy (x : I → ℝ) := ∑ i, x i ^ 2

def composed (p : I → ℝ → ℝ) (x : I → ℝ) := ∑ i, p i (x i)

def boltz (p : I → ℝ → ℝ) (x : I → ℝ) := Real.exp (composed p x)

def Soft (p : ℝ → ℝ) := ConvexOn ℝ Set.univ (fun x => p x + softness*x^2)

theorem boltz_ratio (p : I → ℝ → ℝ) (x s t : I → ℝ)
    (h : ∀ i, s i = 0 ∨ t i = 0) (u : ℝ) :
    boltz p (x+s+u • t)*boltz p x = boltz p (x+u • t)*boltz p (x+s) := by
  simp only [boltz,composed,← Real.exp_add,← sum_add_distrib]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rcases h i with e|e <;> simp [e,add_comm]

theorem soft_chord {p : ℝ → ℝ} (hp : Soft p) {u : ℝ} (hu : 0 ≤ u) (hv : u ≤ 1)
    (x y : ℝ) : p ((1-u)*x + u*y) ≤ (1-u)*p x + u*p y + softness*(1-u)*u*(x-y)^2 := by
  have h := hp.2 (Set.mem_univ x) (Set.mem_univ y) (sub_nonneg.mpr hv) hu
    (sub_add_cancel 1 u)
  simp only [smul_eq_mul] at h
  linarith

theorem boltz_chord {p : I → ℝ → ℝ} (hp : ∀ i, Soft (p i))
    {x y z : I → ℝ} {u : ℝ} (hu : 0 ≤ u) (hv : u ≤ 1)
    (he : ∀ i, z i = (1-u)*x i + u*y i)
    (hen : (1-u)*u*energy (x-y) ≤ 200000) :
    cushion * boltz p z ≤ (1-u) * boltz p x + u * boltz p y := by
  have h : composed p z ≤ (1-u)*composed p x + u*composed p y +
      softness * ((1-u)*u*energy (x-y)) := by
    simp only [composed,energy,mul_sum,← sum_add_distrib,Pi.sub_apply]
    refine sum_le_sum fun i _ => ?_
    rw [he,← mul_assoc softness,← mul_assoc softness]
    exact soft_chord (hp i) hu hv _ _
  have hg : -rare/2 + composed p z ≤ (1-u)*composed p x + u*composed p y := by
    have := mul_le_mul_of_nonneg_left hen soft_pos.le
    unfold softness at this h
    linarith [rare_pos]
  have hm : cushion ≤ Real.exp (-rare/2) := by
    unfold cushion
    linarith [Real.add_one_le_exp (-rare/2)]
  refine (mul_le_mul_of_nonneg_right hm (Real.exp_pos _).le).trans ?_
  unfold boltz
  rw [← Real.exp_add]
  refine (Real.exp_le_exp.mpr hg).trans ?_
  exact convexOn_exp.2 (Set.mem_univ (composed p x)) (Set.mem_univ (composed p y))
    (sub_nonneg.mpr hv) hu (sub_add_cancel 1 u)

theorem energy_nn (x : I → ℝ) : 0 ≤ energy x := sum_nonneg fun _ _ => sq_nonneg _

theorem boltz_smooth {p : I → ℝ → ℝ} (hp : ∀ i, Soft (p i))
    {t : I → ℝ} (ht : energy t ≤ 200000) : Smooth (boltz p) t cushion := by
  refine ⟨fun _ => Real.exp_pos _,cushion_pos,?_,?_⟩
  · intro x u hu hv
    refine boltz_chord hp hu hv (fun i => ?_) ?_
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    have e : energy (x-(x+t)) = energy t := by simp [energy]
    rw [e]
    exact (mul_le_of_le_one_left (energy_nn t) (by nlinarith [sq_nonneg u])).trans ht
  intro x u hu hv
  let y := x+u • t
  let z := x+(1-u) • t - t
  have hm : ∀ i, x i = (1-(1/2:ℝ))*y i + (1/2:ℝ)*z i := by
    intro i
    simp only [y,z,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    ring
  have he : (1-(1/2:ℝ))*(1/2)*energy (y-z) ≤ 200000 := by
    refine le_trans ?_ ht
    simp only [energy,mul_sum]
    refine sum_le_sum fun i _ => ?_
    simp only [y,z,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    convert mul_le_of_le_one_left (sq_nonneg (t i)) (show u^2 ≤ 1 by nlinarith) using 1
    ring
  have h := boltz_chord hp (by norm_num) (by norm_num) hm he
  change 2*cushion*boltz p x ≤ boltz p y + boltz p z
  linarith

end QXY.Ray
