module

public import QXY.Certify
public import QXY.Mean
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Releasing all isolated integer pins while freezing the neighborhoods of failures. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Ray

variable {n : ℕ} {M : Medium n} {R : Rules} {p q : ℝ} {f : Plane → ℝ}

theorem Wins.mix (h : Wins M R p) (k : Wins M R q) : Wins M R (mix p q) := by
  obtain ⟨d,hd,h⟩ := h
  obtain ⟨e,he,k⟩ := k
  refine ⟨d*e,Nat.mul_pos hd he,?_⟩
  intro a ha hv
  have hk := k.multiple hd
  rw [Nat.mul_comm e] at hk
  have hl := mix_mono (h.multiple he a ha hv) (hk a ha hv)
  rw [mix_self] at hl
  exact le_trans (le_of_eq (by unfold Ray.mix; ring)) hl

theorem point_still (c : Site n) (f : Plane → ℝ) : StillAt f c 0 := by
  intro x _ y he
  rw [sep_zero (Nat.eq_zero_of_le_zero he)]

def pins (X : Finset (Site n)) (d : ℕ) (f : Plane → ℝ) := ∀ c ∈ X, Pin f c d

def initial (B : Finset (Site n)) (L : List (Site n)) (f : Plane → ℝ) :=
  pins B 2 f ∧ ∀ x ∈ L, Pin f x 0

theorem admits_initial {B : Finset (Site n)} {L : List (Site n)} {x : Site n}
    (hx : x ∉ L) (h : ∀ c ∈ B, 2 < dist x c) :
    Admits (initial B L) (spike x) := by
  have h₁ : ∀ c ∈ B, Admits (fun g => Pin g c 2) (spike x) := by
    intro c hc
    have e := zero_still (spike_pulse x) (show 1+2 ≤ dist x c by have := h c hc; omega)
    exact pin_admits e.1 e.2
  have h₂ : ∀ c ∈ L, Admits (fun g => Pin g c 0) (spike x) := by
    intro c hc
    have e : c ≠ x := fun he => hx (he ▸ hc)
    exact pin_admits (point_still _ _) (by simp [spike,e])
  exact ⟨⟨fun c hc => (h₁ c hc).1,fun c hc => (h₂ c hc).1⟩,
    fun g hg u => ⟨fun c hc => (h₁ c hc).2 g (hg.1 c hc) u,
      fun c hc => (h₂ c hc).2 g (hg.2 c hc) u⟩⟩

theorem start_step (B : Finset (Site n)) (L : List (Site n)) (x : Site n) (hx : x ∉ L)
    (h : Wins M (initial B L) p) (k : Wins M (initial (insert x B) L) q) :
    Wins M (initial B (x::L)) (mix p q) := by
  by_cases he : ∀ c ∈ B, 2 < dist x c
  · have h₁ : Wins M (fun g => initial B L g ∧ StillAt g x 0) p :=
      h.weaken fun _ _ hg => ⟨hg,point_still x _⟩
    have h₂ : Wins M (fun g => initial B L g ∧ Pin g x (1+1)) q :=
      k.weaken fun _ _ hg => ⟨⟨fun y hy => hg.1 y (mem_insert_of_mem hy),hg.2⟩,
        hg.1 x (mem_insert_self ..)⟩
    have hh := pin_release (spike_pulse x) (admits_initial hx he) (by decide)
      (point_still x _) (by simp [spike]) h₁ h₂
    refine hh.weaken fun g _ hg => ⟨hg.1.1,?_⟩
    simpa only [List.forall_mem_cons] using And.intro hg.2 hg.1.2
  push Not at he
  obtain ⟨c,hc,hd⟩ := he
  have h₁ : Wins M (initial B (x::L)) p := by
    refine h.weaken fun g hg hf => ⟨hf.1,?_⟩
    rw [List.forall_mem_cons]
    rw [dist_symm] at hd
    exact ⟨(hf.1 c hc).covers hg (by simpa),hf.2⟩
  refine h₁.mix (k.weaken fun g _ hf => ⟨fun y hy => hf.1 y (mem_insert_of_mem hy),?_⟩)
  rw [List.forall_mem_cons]
  exact ⟨(hf.1 x (mem_insert_self ..)).shrink (by decide),hf.2⟩

theorem insert_eq_union {D : Type} [DecidableEq D] (x : D) (B S : Finset D) :
    B ∪ insert x S = insert x B ∪ S := by
  ext
  simp only [mem_union,mem_insert]
  tauto

theorem boot (L : List (Site n)) (hL : L.Nodup) (B : Finset (Site n))
    (P : Finset (Site n) → ℝ) (h : ∀ X, Wins M (pins X 2) (P X)) :
    Wins M (initial B L) (roll L (fun F => P (B ∪ F))) := by
  induction L generalizing B with
  | nil =>
    rw [roll_nil,union_empty]
    exact (h B).weaken fun _ _ hf => ⟨hf,by simp⟩
  | cons x L ih =>
    obtain ⟨hx,hL⟩ := List.nodup_cons.mp hL
    rw [roll_cons]
    refine start_step B L x hx (ih hL B) ?_
    refine Eq.mpr (congrArg (Wins M (initial (insert x B) L)) ?_) (ih hL (insert x B))
    exact (roll L).congr fun S => congrArg P (insert_eq_union x B S)

end QXY.Ray
