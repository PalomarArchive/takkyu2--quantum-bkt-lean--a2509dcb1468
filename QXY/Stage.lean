module

public import QXY.Begin
public import QXY.Islands
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Applying the local release to separated groups at a single scale. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Ray

variable {n j : ℕ} {s : Roads n j} {X A F : Finset (Site n)} {L : List (Site n)}
  {M : Medium n} {p q : ℝ} {c : Site n} {f : Plane → ℝ}

structure Book (s : Roads n j) (X A F : Finset (Site n)) (L : List (Site n))
    (f : Plane → ℝ) : Prop where
  past : Flat s f
  rest : pins (untouched j X) (radius j) f
  freed : ∀ y ∈ A, StillAt f y (4*radius j)
  held : pins F (17*radius j+1) f
  left : ∀ y ∈ L, Pin f y (4*radius j)

theorem admit_book (s : Roads n j) (hc : c ∈ leaders j X)
    (ha : ∀ y ∈ A, y ∈ leaders j X ∧ c ≠ y)
    (hb : ∀ y ∈ F, y ∈ leaders j X ∧ c ≠ y)
    (hl : ∀ y ∈ L, y ∈ leaders j X ∧ c ≠ y) :
    Admits (Book s X A F L) (wave s c) := by
  have aux : ∀ y ∈ leaders j X, c ≠ y → ∀ d ≤ 17*radius j+1,
      Admits (fun g => Pin g y d) (wave s c) := by
    intro y hy hny d hd
    have ht := spread j X c hc y hy hny
    have := radius_pos j
    have := margin j
    have hz := zero_still (wave_pulse s c) (show 17*radius j+d ≤ dist c y by omega)
    exact pin_admits hz.1 hz.2
  have h₁ : ∀ y ∈ untouched j X, Admits (fun g => Pin g y (radius j)) (wave s c) := by
    intro y hy
    have ht := uncovered_far hc hy
    have := margin j
    have hz := zero_still (wave_pulse s c) (show 17*radius j+radius j ≤ dist c y by omega)
    exact pin_admits hz.1 hz.2
  have h₂ := fun y hy => (aux y (ha y hy).1 (ha y hy).2 (4*radius j) (by omega)).1.1
  have h₃ := fun y hy => aux y (hb y hy).1 (hb y hy).2 (17*radius j+1) le_rfl
  have h₄ := fun y hy => aux y (hl y hy).1 (hl y hy).2 (4*radius j) (by omega)
  exact ⟨⟨wave_flat s c,fun y hy => (h₁ y hy).1,h₂,
    fun y hy => (h₃ y hy).1,fun y hy => (h₄ y hy).1⟩,
    fun g hg u => ⟨flat_sub hg.past (wave_flat s c) _,
      fun y hy => (h₁ y hy).2 _ (hg.rest y hy) u,
      fun y hy => still_sub (hg.freed y hy) (h₂ y hy) _,
      fun y hy => (h₃ y hy).2 _ (hg.held y hy) u,
      fun y hy => (h₄ y hy).2 _ (hg.left y hy) u⟩⟩

theorem wave_still (s : Roads n j) (c : Site n) :
    StillAt (wave s c) c (4*radius j) := by
  intro x hx y hy
  rw [wave_one s c ((dist_le hx rfl).trans hy),wave_one s c (by rw [hx,dist_self]; omega)]

theorem release_leader (ha : Admits (Book s X A F L) (wave s c))
    (hs : Wins M (Book s X (insert c A) F L) p)
    (hf : Wins M (Book s X A (insert c F) L) q) :
    Wins M (Book s X A F (c::L)) (mix p q) := by
  have hs' : Wins M (fun f => Book s X A F L f ∧ StillAt f c (4*radius j)) p :=
    hs.weaken fun _ _ h => ⟨⟨h.past,h.rest,fun y hy => h.freed y (mem_insert_of_mem hy),
      h.held,h.left⟩,h.freed _ (mem_insert_self ..)⟩
  have hf' : Wins M (fun f => Book s X A F L f ∧ Pin f c (17*radius j+1)) q :=
    hf.weaken fun _ _ h => ⟨⟨h.past,h.rest,h.freed,fun y hy => h.held y (mem_insert_of_mem hy),
      h.left⟩,h.held _ (mem_insert_self ..)⟩
  have h₀ := pin_release (wave_pulse s c) ha (by omega : 4*radius j ≤ 17*radius j+1)
    (wave_still s c) (wave_one s c (by simp)) hs' hf'
  refine h₀.weaken fun _ _ h => ⟨h.1.past,h.1.rest,h.1.freed,h.1.held,?_⟩
  rw [List.forall_mem_cons]
  exact ⟨h.2,h.1.left⟩

end QXY.Ray
