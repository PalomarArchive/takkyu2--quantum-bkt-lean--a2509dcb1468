module

public import QXY.Pegs
public import QXY.Islands
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Old and new constraints on edges, and the release of one separated center. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Dipole

open QXY.Ray

variable {n j : ℕ} {s : Roads n j} {X A F : Finset (Site n)} {L : List (Site n)}
  {Z : Zone n} {P : Stream n} {p q : ℝ} {c : Site n}

abbrev Mask (n : ℕ) := Bond n → Prop
variable {K : Mask n}

def Respects (K : Mask n) (s : Roads n j) :=
  ∀ f : Surface n, Flat s (lift f) → ∀ e, K e → rot n f e = 0

def Closed (K : Mask n) (v : Stream n) := ∀ e, K e → v e = 0

def deeper (K : Mask n) (j : ℕ) (A : Finset (Site n)) : Mask n :=
  fun e => K e ∨ ∃ c ∈ A, inner c (4*radius j) e

theorem respects_next (h : Respects K s) (hh : huge n j) (ha : Spread j A) :
    Respects (deeper K j A) (close s hh ha) := by
  intro f hf e he
  rcases he with he|⟨c,hc,he⟩
  · exact h f hf.old e he
  have h₁ := hf.near (show over A (pick c) by simpa [over])
  have h₂ (x : Site n) (hx : dist c x ≤ 4*radius j) : f x = f c := by
    obtain ⟨v,hv,he⟩ := dist_lift (pick c) x
    rw [project_pick] at he
    simpa only [lift,hv,project_pick] using h₁ v (he.le.trans hx)
  rw [rot_at,h₂ _ he.1,h₂ _ he.2,sub_self]

theorem closed_sub {k : ℤ} {f g : Surface n} (h : Closed K (via P k g))
    (hf : Closed K (rot n f)) (u : ℝ) : Closed K (via P k (g-u • f)) := by
  intro e he
  rw [via_sub,Pi.sub_apply,Pi.smul_apply,h e he,hf e he,smul_zero,sub_zero]

structure Ledger (P : Stream n) (K : Mask n) (j : ℕ) (X A F : Finset (Site n))
    (L : List (Site n)) (k : ℤ) (f : Surface n) : Prop where
  past : Closed K (via P k f)
  rest : pegs P (untouched j X) (radius j) k f
  freed : ∀ y ∈ A, Blank (via P k f) y (4*radius j)
  held : pegs P F (17*radius j+1) k f
  left : ∀ y ∈ L, Peg P k f y (4*radius j)

theorem clear_ledger (P : Stream n) (hs : Respects K s) (hc : c ∈ leaders j X)
    (ha : ∀ y ∈ A, y ∈ leaders j X ∧ c ≠ y)
    (hb : ∀ y ∈ F, y ∈ leaders j X ∧ c ≠ y)
    (hl : ∀ y ∈ L, y ∈ leaders j X ∧ c ≠ y) :
    ClearFor (Ledger P K j X A F L) (lower n (wave s c)) := by
  have aux : ∀ y ∈ leaders j X, c ≠ y → ∀ d ≤ 17*radius j+1,
      ClearFor (fun k g => Peg P k g y d) (lower n (wave s c)) := by
    intro y hy hny d hd
    have ht := spread j X c hc y hy hny
    have := radius_pos j
    have := margin j
    have hz := far_blank (wave_pulse s c) (show 17*radius j+d ≤ dist c y by omega)
    exact clear_peg P hz.1 hz.2
  have h₁ : ∀ y ∈ untouched j X, ClearFor (fun k g => Peg P k g y (radius j)) (lower n (wave s c)) := by
    intro y hy
    have ht := uncovered_far hc hy
    have := margin j
    have hz := far_blank (wave_pulse s c) (show 17*radius j+radius j ≤ dist c y by omega)
    exact clear_peg P hz.1 hz.2

  have h₂ : ∀ y ∈ A, Blank (rot n (lower n (wave s c))) y (4*radius j) := by
    intro y hy
    simpa only [via_zero] using (aux y (ha y hy).1 (ha y hy).2 (4*radius j) (by omega)).1.1
  have h₃ := fun y hy => aux y (hb y hy).1 (hb y hy).2 (17*radius j+1) le_rfl
  have h₄ := fun y hy => aux y (hl y hy).1 (hl y hy).2 (4*radius j) (by omega)
  have hw : Closed K (rot n (lower n (wave s c))) :=
    hs _ (by rw [lift_lower (wave_lifted s c)]; exact wave_flat s c)
  exact ⟨⟨by rw [via_zero]; exact hw,fun y hy => (h₁ y hy).1,by rw [via_zero]; exact h₂,
    fun y hy => (h₃ y hy).1,fun y hy => (h₄ y hy).1⟩,
    fun k g hg u => ⟨closed_sub hg.past hw _,
      fun y hy => (h₁ y hy).2 _ _ (hg.rest y hy) u,
      fun y hy => (hg.freed y hy).sub (h₂ y hy) _,
      fun y hy => (h₃ y hy).2 _ _ (hg.held y hy) u,
      fun y hy => (h₄ y hy).2 _ _ (hg.left y hy) u⟩⟩

def plateau (s : Roads n j) (c : Site n) := lower n (wave s c)

theorem plateau_one (s : Roads n j) (c : Site n) {x : Site n} (hx : dist c x ≤ 4*radius j) :
    plateau s c x = 1 := wave_one s c (by simpa)

theorem free_center (ha : ClearFor (Ledger Z.P K j X A F L) (lower n (wave s c)))
    (hs : Succeed Z (Ledger Z.P K j X (insert c A) F L) p)
    (hf : Succeed Z (Ledger Z.P K j X A (insert c F) L) q) :
    Succeed Z (Ledger Z.P K j X A F (c::L)) (mix p q) := by
  have hs' : Succeed Z (fun k f => Ledger Z.P K j X A F L k f ∧ Blank (via Z.P k f) c (4*radius j)) p :=
    hs.weaken fun _ _ h => ⟨⟨h.past,h.rest,fun y hy => h.freed y (mem_insert_of_mem hy),
      h.held,h.left⟩,h.freed _ (mem_insert_self ..)⟩
  have hf' : Succeed Z (fun k f => Ledger Z.P K j X A F L k f ∧ Peg Z.P k f c (17*radius j+1)) q :=
    hf.weaken fun _ _ h => ⟨⟨h.past,h.rest,h.freed,fun y hy => h.held y (mem_insert_of_mem hy),
      h.left⟩,h.held _ (mem_insert_self ..)⟩
  have h₀ := release_peg (wave_pulse s c) ha (by omega : 4*radius j ≤ 17*radius j+1)
    (blank_constant (fun x => plateau_one s c (x := x))) (plateau_one s c (by simp)) hs' hf'
  refine h₀.weaken fun _ _ h => ⟨h.1.past,h.1.rest,h.1.freed,h.1.held,?_⟩
  rw [List.forall_mem_cons]
  exact ⟨h.2,h.1.left⟩

end QXY.Dipole
