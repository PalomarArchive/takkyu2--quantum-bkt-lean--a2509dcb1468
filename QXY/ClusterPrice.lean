module

public import QXY.ClusterBook
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The two coupled probability recursions from the catalog of witnesses. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Cluster

open QXY.Ray QXY.Rough

open QXY.Rings

variable {n d r k h D m : ℕ} {x y z : Site n} {A B F : Finset (Site n)}
variable {u v : Plane} {s : Site n → Site n}
variable {a b : ℝ} {t : Chance}

def normalCost (d : ℕ) (a b : ℝ) (t : Chance) :=
  t.prob*a + volume d/2*a^2 + b

def largeCost (d : ℕ) (a b : ℝ) :=
  (volume d:ℝ)^2/2*a^3 + volume d*a*b

theorem add_entry {X : Type} [DecidableEq X] {f : X → ℝ} (hf : ∀ x, 0 ≤ f x) (x : X) (S : Finset X) :
    (∑ y ∈ insert x S, f y) ≤ f x + ∑ y ∈ S, f y := by
  by_cases h : x ∈ S
  · rw [insert_eq_of_mem h]
    exact le_add_of_nonneg_left (hf x)
  rw [sum_insert h]

theorem image_cost {X I : Type} [DecidableEq X] {f : X → ℝ} (g : I → X) {S : Finset I}
    {v y : ℝ} (hh : 0 ≤ y) (h : (S.card:ℝ) ≤ v) (ht : ∀ i ∈ S, f (g i) = y) :
    (∑ x ∈ S.image g, f x) ≤ v*y := by
  have he : (∑ x ∈ S.image g, f x) = (S.image g).card*y := by
    rw [← nsmul_eq_mul,← sum_const]
    refine sum_congr rfl fun x hx => ?_
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    exact ht i hi
  rw [he]
  exact mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr card_image_le).trans h) hh

theorem ordinary_due (ha : 0 ≤ a) (hb : 0 ≤ b) (x : Site n) :
    (∑ W ∈ ordinary d k x, billing W a b t) ≤ normalCost d a b t := by
  let f := fun W : Finset (Mark n) => billing W a b t
  have hf : ∀ W, 0 ≤ f W := billing_nn ha hb
  have hc : (∑ W ∈ couples d k x, f W) ≤ volume d/2*a^2 := by
    unfold couples
    refine image_cost (f:=f) (couple k x) (y:=a^2) (v:=volume d/2) (by positivity) ?_ ?_
    · refine (Nat.cast_le.mpr (card_filter_le ..)).trans ?_
      have : (2:ℝ)*(forward d).card ≤ volume d := by exact_mod_cast forward_count d
      linarith
    intro i hi
    have h := (mem_filter.mp hi).2
    simp [f,billing,couple,small,h,fares,tariff,sq]
  unfold ordinary
  refine (add_entry hf {large x} _).trans ((add_le_add_right
    ((add_entry hf {small x,flag x} (couples d k x)).trans (add_le_add_right hc _)) _).trans_eq ?_)
  simp [f,billing,large,small,flag,fares,tariff,normalCost]
  ring

theorem extra_due (ha : 0 ≤ a) (hb : 0 ≤ b) (x : Site n) :
    (∑ W ∈ extra d x, billing W a b t) ≤ largeCost d a b := by
  let f := fun W : Finset (Mark n) => billing W a b t
  have hf : ∀ W, 0 ≤ f W := billing_nn ha hb
  have hc : (∑ W ∈ triples d x, f W) ≤ (volume d:ℝ)^2/2*a^3 := by
    unfold triples
    refine image_cost (f:=f) (triple x) (y:=a^3) (v:=(volume d:ℝ)^2/2) (by positivity) ?_ ?_
    · refine (Nat.cast_le.mpr (card_filter_le ..)).trans ?_
      have : (2:ℝ)*(leaves d).card ≤ (volume d:ℝ)*volume d := by exact_mod_cast leaves_count d
      linarith
    intro i hi
    obtain ⟨h₁,h₂,h₃⟩ := (mem_filter.mp hi).2
    simp [f,billing,triple,small,h₁,h₂,h₃,fares,tariff]
    ring
  have he : (∑ W ∈ (tile d).image (attached x), f W) ≤ volume d*(b*a) :=
    image_cost (f:=f) (attached x) (S:=tile d) (y:=b*a) (v:=volume d) (by positivity) (by rw [tile_card]) fun i _ => by
      simp [f,billing,attached,small,large,fares,tariff]
  unfold extra
  refine (le_add_of_nonneg_right (sum_nonneg (s:=(tile d).image (attached x) ∩ triples d x)
    (fun W _ => hf W))).trans (sum_union_inter.le.trans ((add_le_add he hc).trans_eq ?_))
  unfold largeCost
  ring

theorem catalog_due (ha : 0 ≤ a) (hb : 0 ≤ b) {a' b' : ℝ}
    (h₁ : normalCost d a b t ≤ a') (h₂ : largeCost d a b ≤ b') (n k : ℕ) :
    Due (catalog d k (n:=n)) (fares a b t) (tariff a' b') := by
  rintro (x|x)
  · exact (ordinary_due (k:=k) (t:=t) (d:=d) ha hb x).trans h₁
  exact (extra_due (t:=t) (d:=d) ha hb x).trans h₂

end QXY.Cluster
