module

public import QXY.PrismTerms
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Uniform winding reward under the improved defect budget. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Cluster

open QXY.Ray QXY.Rough

open QXY.Pulse QXY.Polar

variable {n : ℕ} {P : Finset (Site n) → ℝ} {a : ℝ}

theorem square_wins (he : Even (side n)) (hP : PrePass (PrismClass n) he P) : Prize P := by
  intro B D b hw
  let M := prism.system n b
  let a := forced B D
  have ht (e : Bond n) : Weight (fun j => if Clear B e then approx j else bit (j = 0)) := by
    by_cases h : Clear B e
    · simpa only [h,ite_true] using hw
    simpa only [h,ite_false] using point_weight (0:ℤ)
  have hw' : Weight (streamWeight B D (fun _ => approx)) :=
    (Ray.weight_product (D := fun _ => ℤ) (w := fun e j =>
      if Clear B e then approx j else bit (j = 0)) ht).mask _
  have h₁ := forced_support B D M.w
  have ha : Density M.w a := by
    refine ⟨fun _ => mul_nonneg (renorm_pos B).le (bit_nn _),?_⟩
    have h := realFlow_inj.hasSum_iff (f := fun x => M.w x * a x)
      (a := ∑' z, streamWeight B D (fun _ => approx) z) (fun x hx => not_ne_iff.mp fun hg => hx (h₁ hg))
    exact (h.mp (hw'.sum.hasSum.congr_fun fun z => forced_eq B D b z)).summable
  have hb : BoundaryOne (centers he B) a := by
    intro f hf hi hv x
    unfold a forced
    rw [(center_spec he B).boundary D f hf hi hv]
  have ht := hP M ⟨b,rfl⟩ B a ha hb
  have h₂ : Function.support (fun x => M.w x * a x * bit (M.W x ≠ 0)) ⊆
      Set.range realFlow := by
    intro x hx
    exact h₁ (fun he => hx (by change M.w x * a x * _ = 0; exact mul_eq_zero_of_left he _))
  rw [massOf,← realFlow_inj.tsum_eq h₁,← realFlow_inj.tsum_eq h₂] at ht
  simpa only [Function.comp_apply,M,a,forced_eq,Reward,beyond,Ground.W,show (prism.system n b).shift = b from rfl] using ht


theorem prize_exists (he : Even (side n)) (ha : 0 ≤ a) (hb : a ≤ 45/1000000) :
    ∃ P : Finset (Site n) → ℝ, AdmissibleLaw a payoff P ∧ Prize P := by
  obtain ⟨P,hP,hq⟩ := combined_law he (prism_terms n) prism_initial ha
    (by unfold startingRate opening; dsimp; linarith)
  exact ⟨P,hP,square_wins he hq⟩

end QXY.Cluster
