module

public import QXY.RollMoment
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Finite product probabilities with a scale-dependent error budget. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Rough

open QXY.Ray

structure Chance where
  prob : ℝ
  lo : 0 ≤ prob
  hi : prob ≤ 1

variable (q : Chance) {X : Type}

def blend (a b : ℝ) := (1-q.prob)*a + q.prob*b

theorem blend_self (x : ℝ) : blend q x x = x := by unfold blend; ring

theorem blend_mono {x y a b : ℝ} (h : x ≤ y) (k : a ≤ b) : blend q x a ≤ blend q y b :=
  add_le_add (mul_le_mul_of_nonneg_left h (sub_nonneg.mpr q.hi))
    (mul_le_mul_of_nonneg_left k q.lo)

def deal (A B : Mean X) : Mean X where
  apply f := blend q (A f) (B f)
  const a := by rw [A.const,B.const,blend_self]
  add f g := by rw [A.add,B.add]; unfold blend; ring
  scale a f := by rw [A.scale,B.scale]; unfold blend; ring
  mono h := blend_mono q (A.mono h) (B.mono h)

variable [DecidableEq X]

def coins : List X → Mean (Finset X)
  | [] => atom ∅
  | x :: xs => deal q (coins xs) ((coins xs).map (fun S => insert x S))

theorem coins_nil (f : Finset X → ℝ) : coins q [] f = f ∅ := by rw [coins]; rfl

theorem coins_cons (x : X) (xs : List X) (f : Finset X → ℝ) :
    coins q (x :: xs) f = blend q (coins q xs f) (coins q xs (fun S => f (insert x S))) := by
  rw [coins]; rfl

theorem coins_mono (xs : List X) {f g : Finset X → ℝ}
    (h : ∀ S, (∀ x ∈ S, x ∈ xs) → f S ≤ g S) : coins q xs f ≤ coins q xs g := by
  induction xs generalizing f g with
  | nil =>
    rw [coins_nil,coins_nil]
    exact h ∅ (by simp)
  | cons x xs ih =>
    rw [coins_cons,coins_cons]
    refine blend_mono q (ih fun S hS => h S (fun y hy => List.mem_cons_of_mem _ (hS y hy))) ?_
    refine ih fun S hS => h (insert x S) ?_
    intro y hy
    exact List.mem_cons.mpr ((mem_insert.mp hy).imp_right (hS y))

theorem coins_congr (xs : List X) {f g : Finset X → ℝ}
    (h : ∀ S, (∀ x ∈ S, x ∈ xs) → f S = g S) : coins q xs f = coins q xs g :=
  le_antisymm (coins_mono q xs fun S hS => (h S hS).le) (coins_mono q xs fun S hS => (h S hS).ge)

variable {L : List X} {x : X}

theorem coins_hit (hn : L.Nodup) (hx : x ∈ L)
    {f : Finset X → ℝ} (hf : ∀ S, f (insert x S) = f S) :
    coins q L (fun S => bit (x ∈ S)*f S) = q.prob * coins q L f := by
  induction L generalizing f with
  | nil => contradiction
  | cons y L ih =>
    obtain ⟨hy,hn⟩ := List.nodup_cons.mp hn
    rw [coins_cons,coins_cons]
    rcases List.mem_cons.mp hx with rfl|hx
    · have hz : coins q L (fun S => bit (x ∈ S)*f S) = 0 := by
        refine Eq.trans ?_ ((coins q L).const 0)
        refine coins_congr q L fun S hS => ?_
        rw [bit_false (fun h => hy (hS x h)),zero_mul]
      simp only [hz,mem_insert_self,bit_true,one_mul,hf,blend, mul_zero,zero_add]
      change q.prob * coins q L f = q.prob * ((1-q.prob)*coins q L f + q.prob*coins q L f)
      ring
    have hne : x ≠ y := fun h => hy (h ▸ hx)
    have hh : ∀ S, f (insert y (insert x S)) = f (insert y S) := by
      intro S
      rw [insert_comm,hf]
    simp only [mem_insert,hne,false_or,ih hn hx hf,ih hn hx (f := fun S => f (insert y S)) hh]
    unfold blend
    ring

theorem coins_product {s : Finset X} (hn : L.Nodup) (hs : ∀ y ∈ s, y ∈ L)
    (a : X → ℝ) :
    coins q L (fun F => ∏ y ∈ s, (a y + bit (y ∈ F))) = ∏ y ∈ s, (a y + q.prob) := by
  induction s using Finset.induction_on with
  | empty => simp [Mean.const]
  | @insert y s hy ih =>
    let f := fun F : Finset X => ∏ z ∈ s, (a z + bit (z ∈ F))
    have hf : ∀ F, f (insert y F) = f F := by
      intro F
      refine prod_congr rfl fun z hz => ?_
      have he : z ≠ y := by rintro rfl; contradiction
      simp only [mem_insert,he,false_or]
    have h := coins_hit q hn (hs y (mem_insert_self ..)) hf
    have h₁ : coins q L f = _ := ih fun z hz => hs z (mem_insert_of_mem hz)
    simp only [prod_insert hy]
    change coins q L (fun F => (a y + bit (y ∈ F))*f F) = _
    simp only [add_mul,Mean.add,Mean.scale,h,h₁]

theorem coins_union {s : Finset X} (hn : L.Nodup) (hs : ∀ y ∈ s, y ∈ L)
    (B : Finset X) :
    coins q L (fun F => bit (s ⊆ B ∪ F)) ≤ ∏ y ∈ s, (bit (y ∈ B) + q.prob) := by
  rw [← coins_product q hn hs (fun y => bit (y ∈ B))]
  refine (coins q L).mono fun F => ?_
  rw [bit_subset]
  refine prod_le_prod₀ (fun i _ => bit_nn _) fun i _ => ?_
  by_cases h : i ∈ B
  · rw [bit_true h]
    exact (bit_le _).trans (le_add_of_nonneg_right (bit_nn _))
  rw [bit_false h,zero_add,mem_union,or_iff_right h]

end QXY.Rough
