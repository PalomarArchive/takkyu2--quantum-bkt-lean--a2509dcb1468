module

public import QXY.LatticeHeights
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Finite families of tests pulled back through a fixed operator on heights. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Rings

open QXY.Ray

open QXY.Rough
variable {m h r n : ℕ} {x y u v : Plane} {z a b : ℝ}
variable {f g : Plane → ℝ} {L w : ℝ}
variable {p : ℤ} {A : Finset (Site n)} {c d : Site n} {e : Edge} {q : Bond n}

variable {M : Ground n} {R S T : Rules} {U V : Device} {k : ℕ} {t : Chance}

def Plan (M : Ground n) (U : Device) (R : Rules) (p : ℝ) :=
  ∃ X : Finset Sheet, (∀ f ∈ X, Usable n f ∧ R f) ∧
    ∀ v, Density M.w v → (∀ f ∈ X, Period v (curl n (U f))) →
      p * count M.w M.W v 0 ≤ score M.w M.W v

theorem Plan.none (M : Ground n) (U : Device) (R : Rules) : Plan M U R 0 := by
  refine ⟨∅,by simp,fun v hv _ => ?_⟩
  rw [zero_mul]
  exact score_nn M.pos hv M.W

theorem Plan.weaken (ha : Plan M U R a) (h : ∀ f, Usable n f → R f → S f) : Plan M U S a := by
  obtain ⟨X,hX,hv⟩ := ha
  exact ⟨X,fun f hf => ⟨(hX f hf).1,h _ (hX f hf).1 (hX f hf).2⟩,hv⟩

theorem Plan.realize (ha : Plan M id R a) : Can M R a := by
  obtain ⟨X,hX,hv⟩ := ha
  obtain ⟨d,hd,hh⟩ := grids (n:=n) (S:=X) fun f hf => (hX f hf).1
  exact ⟨d,hd,fun v h h' => hv _ h fun f hf =>
    h' f (hX f hf).1.rise (hh f hf) (hX f hf).2⟩

theorem Plan.pull (ha : Plan M (U ∘ V) R a)
    (h : ∀ f, Usable n f → R f → Usable n (V f) ∧ S (V f)) : Plan M U S a := by
  obtain ⟨X,hX,hv⟩ := ha
  refine ⟨X.image V,?_,fun v h₁ h₂ => hv _ h₁ fun f hf => h₂ _ (mem_image_of_mem _ hf)⟩
  intro g hg
  obtain ⟨f,hf,rfl⟩ := mem_image.mp hg
  exact h f (hX f hf).1 (hX f hf).2

theorem Plan.blend (t : Chance) (ha : Plan M U R a) (hb : Plan M U R b) :
    Plan M U R (Rough.blend t a b) := by
  obtain ⟨X,hX,hv⟩ := ha
  obtain ⟨Y,hY,hw⟩ := hb
  refine ⟨X ∪ Y,fun f hf => (mem_union.mp hf).elim (hX f) (hY f),?_⟩
  intro v hh ht
  have h := blend_mono t (hv _ hh fun f hf => ht f (mem_union_left _ hf))
    (hw _ hh fun f hf => ht f (mem_union_right _ hf))
  rw [blend_self] at h
  exact le_trans (le_of_eq (by unfold Rough.blend; ring)) h

theorem Plan.branch (hU : Straight U) (hp : Split M (curl n (U f)) t)
    (hf : Usable n f) (hl : Lifted n 0 f) (ht : R f)
    (hs : ∀ g, S g → R (g - (g (pick c)) • f))
    (hu : ∀ g, Usable n g → T g → R g ∧ ∀ e, curl n (U g) e = 0 ∨ curl n (U f) e = 0)
    (ha : Plan M U S a) (hb : Plan M U T b) : Plan M U R (Rough.blend t a b) := by
  obtain ⟨X,hX,hv⟩ := ha
  obtain ⟨Y,hY,hw⟩ := hb
  let W := fun g : Sheet => g - g (pick c) • f
  refine ⟨insert f (X.image W ∪ Y),?_,?_⟩
  · intro g hg
    rcases mem_insert.mp hg with rfl|hg
    · exact ⟨hf,ht⟩
    rcases mem_union.mp hg with hg|hg
    · obtain ⟨u,hx,rfl⟩ := mem_image.mp hg
      obtain ⟨hr,hs'⟩ := hX u hx
      exact ⟨hr.subtract hf hl (hr.rat _),hs _ hs'⟩
    obtain ⟨hr,hs'⟩ := hY g hg
    exact ⟨hr,(hu g hr hs').1⟩
  intro v h htest
  obtain ⟨d,hd,hgrid⟩ := grids (n:=n) (S:=X) fun g hg => (hX g hg).1
  have : NeZero d := ⟨hd.ne'⟩
  obtain ⟨i,j,hi,hj,hpass,hfail,hsum,hfree,hex⟩ :=
    hp d v h (htest f (mem_insert_self ..))
  have ha : ∀ g ∈ X, Period i (curl n (U g)) := by
    intro g hg
    have ht := htest (W g) (mem_insert_of_mem (mem_union_left _ (mem_image_of_mem _ hg)))
    obtain ⟨k,hk⟩ := hgrid _ hg (pick c)
    rw [show W g = g - g (pick c) • f from rfl,hU g f _,map_sub,map_smul,hk] at ht
    exact hfree _ k ht
  have hb : ∀ g ∈ Y, Period j (curl n (U g)) := by
    intro g hg
    exact hex _ (htest g (mem_insert_of_mem (mem_union_right _ hg)))
      (hu _ (hY g hg).1 (hY g hg).2).2
  have h₁ := hv _ hi ha
  have h₂ := hw _ hj hb
  rw [hpass] at h₁
  rw [hfail] at h₂
  rw [← hsum,Rough.blend]
  exact le_trans (le_of_eq (by ring)) (add_le_add h₁ h₂)

end QXY.Rings
