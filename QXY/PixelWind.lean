module

public import QXY.Envelope
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Local replacements and the final unit shift for a product of mixtures. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Pulse

open QXY.Ray QXY.Rough Real
variable {I K : Type} [Fintype I] [Fintype K] {d : ℕ}

namespace Pixel
variable (P : Pixel K) {n : ℕ} {t : Stream n} {b a q E D H c : ℝ} {z : Chance}

def system (n : ℕ) (r : ℝ) : Ground n :=
  ⟨(P.tensor (Bond n)).w,(P.tensor (Bond n)).positive,r⟩

theorem ratio (r : ℝ) : LocalRatio (P.system n r).w := by
  intro x s t hh u
  simp only [system,tensor_eq,← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  rcases hh i with h|h <;> simp [h,mul_comm]

theorem split (he : 0 ≤ D) (hd : P.Bounded D) (hc : 0 ≤ c) (hp : P.Controls H c)
    (hr : recoil (D*E) ≤ q) (hu : q < 1/4)
    (ha : 0 ≤ a) (hcoeff : 2*(1+q^3) ≤ a*(1-3*q))
    (hcost : 2*a*Real.exp (-2*π*b+b^2*c*E) ≤ z.prob)
    (ht : flux n t = 0) (hm : energy t ≤ E) (hl : ∀ i, |b*t i| ≤ H) (r : ℝ) :
    Split (P.system n r) t z := by
  by_cases h : t = 0
  · subst t; exact split_null _ _
  have hq := P.recoil_bound hm h he hd hr
  have hh := (P.tensor (Bond n)).law h hq hu
  exact even_split (P.ratio _) ht hh
    ((P.tensor (Bond n)).regular h hq hu ha hcoeff (P.test hm h hl hc hp) hcost)

theorem move_pair (he : 0 ≤ D) (hd : P.Bounded D) (h : energy t ≤ 18) (x : Stream n) :
    Real.exp (-18*D)*(P.tensor (Bond n)).w x ≤ (P.tensor (Bond n)).w (x+t) +
      (P.tensor (Bond n)).w (x+ -t) := by
  rw [Spectrum.w,Spectrum.w,Spectrum.w,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  rw [mul_left_comm,← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ ((P.tensor _).nn _)
  let δ := (P.tensor (Bond n)).δ j
  let v := (P.tensor (Bond n)).v j
  have hp : measure δ t ≤ D*18 := P.bound h he hd j
  have h₁ := measure_shift δ t x v 1
  have h₂ := measure_shift δ t x v (-1)
  rw [one_smul] at h₁
  rw [neg_smul,one_smul] at h₂
  by_cases hu : measure δ (x+t-v) ≤ measure δ (x-v) + D*18
  · refine le_trans ?_ (le_add_of_nonneg_right (Real.exp_pos _).le)
    change _ * bell δ v x ≤ bell δ v _
    rw [bell,bell,← Real.exp_add,Real.exp_le_exp]
    linarith
  refine le_trans ?_ (le_add_of_nonneg_left (Real.exp_pos _).le)
  change _ * bell δ v x ≤ bell δ v _
  rw [bell,bell,← Real.exp_add,Real.exp_le_exp]
  linarith

theorem finish (hp : 0 ≤ D) (hd : P.Bounded D) (r : ℝ) :
    Ends (P.system n r) (Real.exp (-18*D)) := by
  let M := P.system n r
  intro t ht he a ha hper
  have hw : ∀ x, M.W (x+t) = M.W x + 1 := by
    intro x
    rw [Ground.W,Ground.W,map_add,ht]
    ring
  have hw' : ∀ x, M.W (x+ -t) = M.W x + -1 := by
    intro x
    rw [Ground.W,Ground.W,map_add,map_neg,ht]
    ring
  have h₂ : Period a (-t) := fun x => by rw [← hper (x + -t),neg_add_cancel_right]
  have hh := (moved_count ha hper hw).add (moved_count ha h₂ hw')
  refine hasSum_le (fun x => ?_) ((slice_density ha M.W 0).total.hasSum.mul_left _) hh
  have hs := P.move_pair hp hd he x
  simpa only [mul_assoc,add_mul,system,M] using
    mul_le_mul_of_nonneg_right hs ((slice_density ha M.W 0).nn x)

end Pixel

end QXY.Pulse
