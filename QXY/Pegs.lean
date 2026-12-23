module

public import QXY.UnitGame
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Releasing a single modular constraint and the initial site-by-site sweep. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Dipole

open QXY.Ray

variable {n d r b : ℕ} {Z : Zone n} {P : Stream n} {c : Site n} {φ : Plane → ℝ}
  {f : Surface n} {p q : ℝ} {R : Rule n}

def ClearFor (R : Rule n) (f : Surface n) :=
  R 0 f ∧ ∀ k g, R k g → ∀ u : ℝ, R k (g-u • f)

theorem clear_peg (P : Stream n) (hf : Blank (rot n f) c d) (he : f c = 0) :
    ClearFor (fun k g => Peg P k g c d) f :=
  ⟨⟨by rw [via_zero]; exact hf,0,by simp [he]⟩,fun _ _ hg u => hg.sub hf he u⟩

theorem release_peg (hf : Pulse c r b φ) (hq : ClearFor R (lower n φ)) (hd : d ≤ b+1)
    (h : Blank (rot n (lower n φ)) c d) (he : lower n φ c = 1)
    (hs : Succeed Z (fun k g => R k g ∧ Blank (via Z.P k g) c d) p)
    (ht : Succeed Z (fun k g => R k g ∧ Peg Z.P k g c (b+1)) q) :
    Succeed Z (fun k g => R k g ∧ Peg Z.P k g c d) (mix p q) := by
  refine Succeed.branch hf ⟨hq.1,by rw [via_zero]; exact h,1,by simp [he]⟩ ?_ ?_ hs ht
  · intro k g hg
    exact ⟨hq.2 _ _ hg.1 _,hg.2.sub h _,0,by simp [he]⟩
  intro k g hg
  exact ⟨⟨hg.1,hg.2.shrink hd⟩,hg.2.1⟩

def pegs (P : Stream n) (X : Finset (Site n)) (d : ℕ) : Rule n :=
  fun k f => ∀ c ∈ X, Peg P k f c d

def raw (P : Stream n) (B : Finset (Site n)) (L : List (Site n)) : Rule n :=
  fun k f => pegs P B 2 k f ∧ ∀ x ∈ L, Peg P k f x 0

theorem clear_raw (P : Stream n) {B : Finset (Site n)} {L : List (Site n)} {x : Site n}
    (hx : x ∉ L) (h : ∀ c ∈ B, 2 < dist x c) :
    ClearFor (raw P B L) (lower n (spike x)) := by
  have h₁ : ∀ c ∈ B, ClearFor (fun k g => Peg P k g c 2) (lower n (spike x)) := by
    intro c hc
    have e := far_blank (spike_pulse x) (show 1+2 ≤ dist x c by have := h c hc; omega)
    exact clear_peg P e.1 e.2
  have h₂ : ∀ c ∈ L, ClearFor (fun k g => Peg P k g c 0) (lower n (spike x)) := by
    intro c hc
    have e : c ≠ x := fun he => hx (he ▸ hc)
    exact clear_peg P (Blank.point _ _) (by simp [lower,spike,e])
  exact ⟨⟨fun c hc => (h₁ c hc).1,fun c hc => (h₂ c hc).1⟩,
    fun k g hg u => ⟨fun c hc => (h₁ c hc).2 k g (hg.1 c hc) u,
      fun c hc => (h₂ c hc).2 k g (hg.2 c hc) u⟩⟩

theorem first_step (B : Finset (Site n)) (L : List (Site n)) (x : Site n) (hx : x ∉ L)
    (h : Succeed Z (raw Z.P B L) p) (k : Succeed Z (raw Z.P (insert x B) L) q) :
    Succeed Z (raw Z.P B (x::L)) (mix p q) := by
  by_cases he : ∀ c ∈ B, 2 < dist x c
  · have h₁ : Succeed Z (fun l g => raw Z.P B L l g ∧ Blank (via Z.P l g) x 0) p :=
      h.weaken fun _ _ hg => ⟨hg,Blank.point _ _⟩
    have h₂ : Succeed Z (fun l g => raw Z.P B L l g ∧ Peg Z.P l g x (1+1)) q :=
      k.weaken fun _ _ hg => ⟨⟨fun y hy => hg.1 y (mem_insert_of_mem hy),hg.2⟩,
        hg.1 x (mem_insert_self ..)⟩
    have hh := release_peg (spike_pulse x) (clear_raw Z.P hx he) (by decide)
      (Blank.point _ _) (by simp [lower,spike]) h₁ h₂
    refine hh.weaken fun _ _ hg => ⟨hg.1.1,?_⟩
    simpa only [List.forall_mem_cons] using And.intro hg.2 hg.1.2
  push Not at he
  obtain ⟨c,hc,hd⟩ := he
  have h₁ : Succeed Z (raw Z.P B (x::L)) p := by
    refine h.weaken fun _ _ hf => ⟨hf.1,?_⟩
    rw [List.forall_mem_cons]
    rw [dist_symm] at hd
    exact ⟨(hf.1 c hc).covers Z.whole (by simpa),hf.2⟩
  refine h₁.combine (k.weaken fun _ _ hf => ⟨fun y hy => hf.1 y (mem_insert_of_mem hy),?_⟩)
  rw [List.forall_mem_cons]
  exact ⟨(hf.1 x (mem_insert_self ..)).shrink (by decide),hf.2⟩

theorem sweep (L : List (Site n)) (hL : L.Nodup) (B : Finset (Site n))
    (ρ : Finset (Site n) → ℝ) (h : ∀ X, Succeed Z (pegs Z.P X 2) (ρ X)) :
    Succeed Z (raw Z.P B L) (roll L (fun F => ρ (B ∪ F))) := by
  induction L generalizing B with
  | nil =>
    rw [roll_nil,union_empty]
    exact (h B).weaken fun _ _ hf => ⟨hf,by simp⟩
  | cons x L ih =>
    obtain ⟨hx,hL⟩ := List.nodup_cons.mp hL
    rw [roll_cons]
    refine first_step B L x hx (ih hL B) ?_
    refine Eq.mpr (congrArg (Succeed Z (raw Z.P (insert x B) L)) ?_) (ih hL (insert x B))
    exact (roll L).congr fun S => congrArg ρ (insert_eq_union x B S)

end QXY.Dipole
