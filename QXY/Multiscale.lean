module

public import QXY.FinalRise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A backward induction principle combining the probability estimates with the geometry. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Cluster

open QXY.Ray QXY.Rough

open QXY.Rings

variable {n d r k h D m : ℕ} {x y z : Site n} {A B F : Finset (Site n)}
variable {u v : Plane} {s : Site n → Site n}
variable {R b : ℕ} {i j : Label n}
variable {M : Ground n} {U V : Device} {E K : ℝ} {t : Chance} {P : Finset (Site n) → ℝ}
variable {G : Rules}
variable {a u a' u' w g E' K' : ℝ} {H : ℕ} {C : Ground n → Prop}

theorem funds_step (ht : Timing d k h r b D R)
    (hj : Cap r h w) (hr : D+2*h-1 ≤ H)
    (he : E*w^2 ≤ E') (hl : K*(1+2*w) ≤ K') (hn : d-k < side n)
    (ha : 0 ≤ a) (hu : 0 ≤ u) (ha' : 0 ≤ a') (hu' : 0 ≤ u')
    (h₁ : normalCost d a u t ≤ a') (h₂ : largeCost d a u ≤ u')
    (hp : ∀ M, C M → ∀ U, Control n D E K U → Available M U r h t)
    (hq : Funds C g 0 R H E' K' a' u') :
    Funds C g k r D E K a u := by
  obtain ⟨Q,hQ,hg,hs⟩ := hq
  refine ⟨fun X => swarm d k t X Q,fun X => ⟨Mean.nonneg _ fun Y => (hQ Y).1,?_⟩,?_,?_⟩
  · exact (Mean.mono _ (g:=fun _ => 1) fun Y => (hQ Y).2).trans_eq (Mean.const _ _)
  · exact fun P hP => hg _ (swarm_bound hP ha hu ha' hu' h₁ h₂ k)
  intro M hm U hU s hs' X
  exact push_step ht hj hr he hl hn hs' hU (hp _ hm _ hU)
    (fun V hV => hs M hm V hV _ (shift_id n)) X

theorem funds_choice (hg : 0 ≤ g) (hg' : g ≤ 1) (hm : ∀ M, C M → Ends M g)
    (hh : E ≤ 9) (ha : 0 ≤ a) (hu : 0 ≤ u)
    (ht : Timing d k h r b D R)
    (hj : Cap r h w) (hr : D+2*h-1 ≤ H)
    (he : E*w^2 ≤ E') (hl : K*(1+2*w) ≤ K')
    (hb : (d:ℝ)^2 * (a+u) ≤ 1/2)
    (ha' : 0 ≤ a') (hu' : 0 ≤ u')
    (h₁ : normalCost d a u t ≤ a') (h₂ : largeCost d a u ≤ u')
    (hp : d-k < side n → ∀ M, C M → ∀ U, Control n D E K U → Available M U r h t)
    (hq : d-k < side n → Funds C g 0 R H E' K' a' u') :
    Funds C g k r D E K a u := by
  rcases lt_or_ge (d-k) (side n) with hn|hn
  · exact funds_step ht hj hr he hl hn ha hu ha' hu' h₁ h₂ (hp hn) (hq hn)
  refine final_funds hg hg' hm hh (le_trans ?_ hb)
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
    (Nat.cast_le.mpr (by omega)) _) (by positivity)

end QXY.Cluster
