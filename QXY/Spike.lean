module

public import QXY.Unpin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Sharp single-site energy and pin radius for the first sweep. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Rough

open QXY.Ray

variable {n : ℕ} {M : Ground n} {z : Chance} {p q : ℝ}

theorem spike_patch (x : Site n) : Patch x 1 1 4 (spike x) := by
  have h := spike_pulse x
  refine ⟨by decide,h.grid,h.zero,h.far,?_,fun e => .inr ⟨rfl,by simpa only [Nat.cast_one,div_one,curl_at] using h.lip _ _ (dual_ends e).1⟩⟩
  let s : Finset (Bond n) :=
    {(x,false),(x,true),(x+step true,false),(x+step false,true)}
  have hs : s.card ≤ 4 := by
    unfold s
    apply (card_insert_le ..).trans
    apply Nat.add_le_add_right
    apply (card_insert_le ..).trans
    apply Nat.add_le_add_right
    apply (card_insert_le ..).trans
    rw [card_singleton]
  have hm : ∀ e, curl n (spike x) e ≠ 0 → e ∈ s := by
    rintro ⟨y,b⟩ he
    have hu : project n unitV = step true := by simp [unitV,project,step]
    have hv : project n unitH = step false := by simp [unitH,project,step]
    by_cases hxy : y = x
    · cases b <;> simp [s,hxy]
    cases b
    · have he' : y - step true = x := by
        by_contra hn
        simp [curl_at,left,right,spike,hu,hxy,hn] at he
      simp [s,← sub_eq_iff_eq_add.mp he']
    have he' : y - step false = x := by
      by_contra hn
      simp [curl_at,left,right,spike,hv,hxy,hn] at he
    simp [s,← sub_eq_iff_eq_add.mp he']
  exact (energy_cost _ hm (fun e => h.lip _ _ (dual_ends e).1)).trans
    (by simpa using (show (s.card:ℝ) ≤ 4 by exact_mod_cast hs))

def initialOne (B : Finset (Site n)) (L : List (Site n)) (f : Plane → ℝ) :=
  pins B 1 f ∧ ∀ x ∈ L, Pin f x 0

theorem admits_initialOne {B : Finset (Site n)} {L : List (Site n)} {x : Site n}
    (hx : x ∉ L) (h : ∀ c ∈ B, 1 < dist x c) :
    Admits (initialOne B L) (spike x) := by
  have h₁ : ∀ c ∈ B, Admits (fun g => Pin g c 1) (spike x) := by
    intro c hc
    have e := zero_still (spike_pulse x) (show 1+1 ≤ dist x c by have := h c hc; omega)
    exact pin_admits e.1 e.2
  have h₂ : ∀ c ∈ L, Admits (fun g => Pin g c 0) (spike x) := by
    intro c hc
    have e : c ≠ x := fun he => hx (he ▸ hc)
    exact pin_admits (point_still _ _) (by simp [spike,e])
  exact ⟨⟨fun c hc => (h₁ c hc).1,fun c hc => (h₂ c hc).1⟩,
    fun g hg u => ⟨fun c hc => (h₁ c hc).2 g (hg.1 c hc) u,
      fun c hc => (h₂ c hc).2 g (hg.2 c hc) u⟩⟩

theorem startOne (hpay : Pays M 4 z) (B : Finset (Site n)) (L : List (Site n)) (x : Site n) (hx : x ∉ L)
    (h : Can M (initialOne B L) p) (k : Can M (initialOne (insert x B) L) q) :
    Can M (initialOne B (x::L)) (blend z p q) := by
  by_cases he : ∀ c ∈ B, 1 < dist x c
  · have h₁ : Can M (fun g => initialOne B L g ∧ StillAt g x 0) p :=
      h.weaken fun _ _ hg => ⟨hg,point_still x _⟩
    have h₂ : Can M (fun g => initialOne B L g ∧ Pin g x 1) q :=
      k.weaken fun _ _ hg => ⟨⟨fun y hy => hg.1 y (mem_insert_of_mem hy),hg.2⟩,
        hg.1 x (mem_insert_self ..)⟩
    have hh := unpin hpay (spike_patch x) (admits_initialOne hx he) (by decide)
      (point_still x _) (by simp [spike]) h₁ h₂
    refine hh.weaken fun g _ hg => ⟨hg.1.1,?_⟩
    simpa only [List.forall_mem_cons] using And.intro hg.2 hg.1.2
  push Not at he
  obtain ⟨c,hc,hd⟩ := he
  have h₁ : Can M (initialOne B (x::L)) p := by
    refine h.weaken fun g hg hf => ⟨hf.1,?_⟩
    rw [List.forall_mem_cons]
    rw [dist_symm] at hd
    exact ⟨(hf.1 c hc).covers hg (by simpa),hf.2⟩
  refine h₁.combine z (k.weaken fun g _ hf => ⟨fun y hy => hf.1 y (mem_insert_of_mem hy),?_⟩)
  rw [List.forall_mem_cons]
  exact ⟨(hf.1 x (mem_insert_self ..)).shrink (by decide),hf.2⟩

theorem bootOne (hpay : Pays M 4 z) (L : List (Site n)) (hL : L.Nodup) (B : Finset (Site n))
    (P : Finset (Site n) → ℝ) (h : ∀ X, Can M (pins X 1) (P X)) :
    Can M (initialOne B L) (coins z L (fun F => P (B ∪ F))) := by
  induction L generalizing B with
  | nil =>
    rw [coins_nil,union_empty]
    exact (h B).weaken fun _ _ hf => ⟨hf,by simp⟩
  | cons x L ih =>
    obtain ⟨hx,hL⟩ := List.nodup_cons.mp hL
    rw [coins_cons]
    refine startOne hpay B L x hx (ih hL B) ?_
    refine Eq.mpr (congrArg (Can M (initialOne (insert x B) L)) ?_) (ih hL (insert x B))
    exact (coins z L).congr fun S => congrArg P (insert_eq_union x B S)

end QXY.Rough
