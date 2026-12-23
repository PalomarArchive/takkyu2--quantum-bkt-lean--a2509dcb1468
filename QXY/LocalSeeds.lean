module

public import QXY.SquareRows1
public import QXY.CoverPrize
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Choose a sparse representative set before moving representatives to plaquettes. -/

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
open QXY.Polar

theorem choose_seed (he : Even (side n)) (B : Finset (Site n)) :
    ∃ S ⊆ B, Sparse S ∧ ∃ s, Shift 1 s ∧ (∀ x ∉ S, s x = x) ∧ centers he B = S.image s := by
  obtain ⟨S,hb,hs,f,hf,hh⟩ := (center_spec he B).mark
  let s := fun x => if x ∈ S then f x else x
  refine ⟨S,hb,hs,s,?_,fun x hx => ite_eq_right hx,hf.trans ?_⟩
  · intro x
    by_cases hx : x ∈ S
    · obtain ⟨i,hi⟩ := hh x hx
      refine ⟨elbow i,?_,?_⟩
      · rcases i with _|(_|_) <;> simp [Small,elbow,unitH,unitV]
      rw [elbow_at,show s x=f x from ite_eq_left hx,hi]
    exact ⟨0,by simp [Small],by simp [s,hx]⟩
  exact image_congr fun x hx => (show s x = f x from ite_eq_left hx).symm

def seed (he : Even (side n)) (B : Finset (Site n)) := (choose_seed he B).choose

theorem seed_tame {Q : Law n} (he : Even (side n)) (hQ : Isolated Q a) (ha : 0 ≤ a) :
    Tame (Q.map (seed he)) a := by
  intro S
  change Q (fun B => bit (S ⊆ seed he B)) ≤ _
  by_cases hs : Sparse S
  · refine (Q.mono ?_).trans (hQ _ hs)
    exact fun B => bit_mono fun ht => ht.trans (choose_seed he B).choose_spec.1
  have hz (B : Finset (Site n)) : bit (S ⊆ seed he B) = 0 := by
    refine bit_false ?_
    intro ht
    exact hs (fun e h₁ h₂ => (choose_seed he B).choose_spec.2.1 e (ht h₁) (ht h₂))
  simp_rw [hz]
  rw [Q.const]
  exact pow_nonneg ha _

end QXY.Cluster
