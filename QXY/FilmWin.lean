module

public import QXY.FilmTerms
public import QXY.FilmPins
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A positive winding reward allowing 26 failed vertices per million in the sparse law. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Mosaic

open QXY.Ray QXY.Pulse Real

variable {a b c d k l n i j r s : ℕ} {x y z t h u v q : ℝ}
open QXY.Rough QXY.Cluster
variable {E : ℝ} {M : Ground n}

open QXY.Polar
variable {P : Finset (Site n) → ℝ} {cost : ℝ}

def Success (P : Finset (Site n) → ℝ) :=
  ∀ B D b, Weight basis → Reward (P B) (beyond n b) (streamWeight B D (fun _ => basis))

theorem film_wins (he : Even (side n)) (hP : PrePass (Design n) he P) : Success P := by
  intro B D b hw
  let M := mural.system n b
  let density := extension B D
  have ht (e : Bond n) : Weight (fun j => if Clear B e then basis j else bit (j = 0)) := by
    by_cases h : Clear B e
    · simpa only [h,ite_true] using hw
    simpa only [h,ite_false] using point_weight (0:ℤ)
  have hw' : Weight (streamWeight B D (fun _ => basis)) :=
    (Ray.weight_product (D := fun _ => ℤ) (w := fun e j =>
      if Clear B e then basis j else bit (j = 0)) ht).mask _
  have h₁ := extension_support B D M.w
  have ha : Density M.w density := by
    refine ⟨fun _ => mul_nonneg (purity_pos B).le (bit_nn _),?_⟩
    have h := realFlow_inj.hasSum_iff (f := fun x => M.w x * density x)
      (a := ∑' z, streamWeight B D (fun _ => basis) z) (fun x hx => not_ne_iff.mp fun hg => hx (h₁ hg))
    exact (h.mp (hw'.sum.hasSum.congr_fun fun z => extension_eq B D b z)).summable
  have hb : BoundaryOne (centers he B) density := by
    intro f hf hi hv x
    unfold density extension
    rw [(center_spec he B).boundary D f hf hi hv]
  have ht := hP M ⟨b,rfl⟩ B density ha hb
  have h₂ : Function.support (fun x => M.w x * density x * bit (M.W x ≠ 0)) ⊆
      Set.range realFlow := by
    intro x hx
    exact h₁ (fun he => hx (by change M.w x * density x * _ = 0; exact mul_eq_zero_of_left he _))
  rw [massOf,← realFlow_inj.tsum_eq h₁,← realFlow_inj.tsum_eq h₂] at ht
  simpa only [Function.comp_apply,M,density,extension_eq,Reward,beyond,Ground.W,show (mural.system n b).shift = b from rfl] using ht


theorem success_exists (he : Even (side n)) (ha : 0 ≤ cost) (hb : cost ≤ 26/1000000) :
    ∃ P : Finset (Site n) → ℝ, AdmissibleLaw cost value P ∧ Success P := by
  obtain ⟨P,hP,hq⟩ := combined_law he (full_terms n) launch_price ha
    (by unfold startingRate launch; dsimp; linarith)
  exact ⟨P,hP,film_wins he hq⟩

end QXY.Mosaic
