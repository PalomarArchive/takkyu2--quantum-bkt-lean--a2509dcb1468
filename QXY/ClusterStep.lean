module

public import QXY.MidpointNodes
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The deterministic regrouping rule preserves a joint bound for both types of marks. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Cluster

open QXY.Ray QXY.Rough

open QXY.Rings

variable {n d r k h D m : ℕ} {x y z : Site n} {A B F : Finset (Site n)}
variable {u v : Plane} {s : Site n → Site n}
variable {a b : ℝ} {t : Chance}

def growth (d k : ℕ) (Y : Finset (Mark n)) :=
  renew d k Y.toLeft.toLeft Y.toLeft.toRight Y.toRight

def swarm (d k : ℕ) (t : Chance) (X : Finset (Label n)) :=
  (coins t (univ : Finset (Site n)).toList).map fun F => renew d k X.toLeft X.toRight F

theorem growth_records (d k : ℕ) (Y : Finset (Mark n)) : Records (catalog d k) (growth d k Y) ∅ Y := by
  simpa only [growth,pool,toLeft_disjSum_toRight] using
    renew_records d k Y.toLeft.toLeft Y.toLeft.toRight Y.toRight

theorem swarm_eq (P : Mean (Finset (Label n))) :
    P.bind (swarm d k t) =
    (merge P (coins t univ.toList)).map (growth d k) := by
  unfold merge swarm growth Mean.map Mean.bind
  simp only [atom,toLeft_disjSum,toRight_disjSum]

theorem swarm_bound {P : Mean (Finset (Label n))} (hp : Joint P (tariff a b))
    (ha : 0 ≤ a) (hb : 0 ≤ b) {a' b'} (ha' : 0 ≤ a') (hb' : 0 ≤ b')
    (h₁ : normalCost d a b t ≤ a') (h₂ : largeCost d a b ≤ b') (k : ℕ) :
    Joint (P.bind (swarm d k t)) (tariff a' b') := by
  rw [swarm_eq]
  exact (hp.merge (joint_coins t)).pass (fares_nn ha hb) (tariff_nn ha' hb')
    (catalog_due ha hb h₁ h₂ n k) _ (growth_records d k)

theorem single_input {P : Mean (Finset (Site n))} (hp : Tame P a) :
    Joint (P.map (fun X => X.disjSum (∅ : Finset (Site n)))) (tariff a 0) := by
  suffices Joint (atom (∅ : Finset (Site n))) (fun _ => 0) from (joint_tame hp).merge this
  intro S
  by_cases h : S = ∅
  · simp [h,atom,bit_true]
  change bit (S ⊆ ∅) ≤ _
  rw [bit_false (by simpa)]
  exact prod_nonneg fun _ _ => le_rfl

end QXY.Cluster
