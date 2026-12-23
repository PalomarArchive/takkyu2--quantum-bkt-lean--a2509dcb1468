module

public import QXY.LocalSeeds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Pass a sparse law through the initial independent tests without an image multiplicity factor. -/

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

theorem boot_schedule (hpay : Pays M 4 t) (L : List (Site n)) (hL : L.Nodup)
    (B : Finset (Site n)) (hs : Shift 1 s) (hh : ∀ x ∉ B, s x = x)
    (P : Finset (Site n) → ℝ) (h : ∀ X, Can M (pins (X.image s) 1) (P X)) :
    Can M (initialOne (B.image s) L) (coins t L (fun F => P (B ∪ F))) := by
  induction L generalizing B with
  | nil =>
    rw [coins_nil,union_empty]
    exact (h B).weaken fun _ _ hf => ⟨hf,by simp⟩
  | cons x L ih =>
    obtain ⟨hx,hL⟩ := List.nodup_cons.mp hL
    rw [coins_cons]
    have h₁ := ih hL B hh
    by_cases he : x ∈ B
    · have hc : Can M (initialOne (B.image s) (x::L)) (coins t L (fun F => P (B ∪ F))) := by
        refine h₁.weaken fun g hg hf => ⟨hf.1,?_⟩
        rw [List.forall_mem_cons]
        exact ⟨(hf.1 (s x) (mem_image_of_mem _ he)).covers hg (by simpa using hs.single x),hf.2⟩
      refine hc.combine t ?_
      refine Eq.mpr (congrArg (Can M (initialOne (B.image s) (x::L))) ?_) hc
      exact (coins t L).congr fun F => congrArg P (by rw [insert_eq_union,insert_eq_of_mem he])
    refine startOne hpay _ L x hx h₁ ?_
    have h₂ := ih hL (insert x B) (fun y hy => hh y (fun e => hy (mem_insert_of_mem e)))
    rw [image_insert,hh _ he] at h₂
    refine Eq.mpr (congrArg (Can M (initialOne (insert x (B.image s)) L)) ?_) h₂
    exact (coins t L).congr fun F => congrArg P (insert_eq_union x B F)

def AdmissibleLaw (a g : ℝ) (P : Finset (Site n) → ℝ) :=
  (∀ X, 0 ≤ P X ∧ P X ≤ 1) ∧ ∀ Q : Law n, Isolated Q a → g/2 ≤ Q P

def PrePass (C : Ground n → Prop) (he : Even (side n)) (P : Finset (Site n) → ℝ) :=
  ∀ M, C M → ∀ B u, Density M.w u → BoundaryOne (centers he B) u →
    P B * massOf M.w u ≤ 2 * ∑' x, M.w x * u x * bit (M.W x ≠ 0)

theorem combined_law (he : Even (side n)) (ht : Terms C g 89 firstChance)
    (hpay : ∀ M, C M → Pays M 4 t) (ha : 0 ≤ a) (hr : a+t.prob ≤ startingRate) :
    ∃ P, AdmissibleLaw a g P ∧ PrePass C he P := by
  obtain ⟨P,hP,hq,hs⟩ := initial_stage ht checked1
  let L := (univ : Finset (Site n)).toList
  let one (V : Finset (Site n)) := P (V.disjSum ∅)
  let Q := fun B => coins t L (fun F => one (seed he B ∪ F))
  have hQ (B) : 0 ≤ Q B ∧ Q B ≤ 1 := by
    refine ⟨(coins t L).nonneg fun F => (hP _).1,?_⟩
    exact ((coins t L).mono (f:=fun F => one (seed he B ∪ F)) (g:=fun _ => 1)
      (fun F => (hP _).2)).trans_eq (Mean.const _ _)
  refine ⟨Q,⟨hQ,?_⟩,?_⟩
  · intro A hA
    exact hq _ (single_input (Tame_up (tame_added t (seed_tame he hA ha)) (add_nonneg ha t.lo) hr))
  intro M hm B u hu hv
  obtain ⟨s,h₁,h₂,hc⟩ := (choose_seed he B).choose_spec.2.2
  have hk (V : Finset (Site n)) : Can M (pins (V.image s) 1) (one V) := by
    refine ((hs M hm id (control_id n) s h₁ (V.disjSum ∅)).weaken ?_).realize
    intro f _ hf x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    exact hf.1 _ (by simpa using hy)
  rw [hc] at hv
  obtain ⟨d,hd,hc⟩ := boot_schedule (hpay M hm) L (nodup_toList _) (seed he B) h₁ h₂ one hk
  refine to_event hu (hQ B).2 (hc u hu fun f hf _ hf' =>
    hv f hf ?_ (fun c hy => (hf'.1 c hy).1))
  exact fun x => whole_lift hf (hf'.2 (project n x) (by simp [L])).2 rfl

end QXY.Cluster
