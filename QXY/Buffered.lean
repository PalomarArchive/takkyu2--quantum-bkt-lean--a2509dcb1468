module

public import QXY.CompactTrial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Release isolated centers using fixed raw heights and a single choice of correction operator. -/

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
variable {D : ℕ} {K E : ℝ}
variable {F : Finset (Site n)} {l : List (Site n)} {P : Finset (Site n) → ℝ}

structure Buffered (R : Rules) (A F : Finset (Site n)) (l : List (Site n))
    (r m : ℕ) (f : Sheet) : Prop where
  old : R f
  still : ∀ y ∈ A, StillAt f y r
  todo : ∀ y ∈ A, y ∈ l → Whole f (pick y)
  failed : ∀ y ∈ A, y ∈ F → Pin f y m

theorem Probe.enroll (hf : Probe c r h f) (hr : Admits R f)
    (hc : c ∈ A) (hl : c ∉ l) (hp : c ∉ F)
    (ha : Apart k A) (hh : h+m ≤ k+1) (hm : r ≤ m) :
    Admits (Buffered R A F l r m) f := by
  have ht {y} (hy : y ∈ A) (hne : c ≠ y) : h+m ≤ dist c y :=
    hh.trans (ha _ hc _ hy hne)
  have hs (y) (hy : y ∈ A) : StillAt f y r := by
    by_cases he : c = y
    · exact he ▸ hf.plateau
    exact (hf.zero (show h+r ≤ dist c y by have := ht hy he; omega)).1
  have hu (y) (hy : y ∈ A) (hy' : y ∈ l) : f (pick y) = 0 :=
    (hf.zero (ht hy (by rintro rfl; contradiction))).2
  have hv (y) (hy : y ∈ A) (hy' : y ∈ F) : Admits (fun g => Pin g y m) f :=
    hf.satisfies (ht hy (by rintro rfl; contradiction))
  refine ⟨⟨hr.1,hs,fun y hy hy' => ⟨0,by simp [hu y hy hy']⟩,
    fun y hy hy' => (hv y hy hy').1⟩,fun g hg u =>
    ⟨hr.2 g hg.old _,fun y hy => still_sub (hg.still y hy) (hs y hy) _,?_,
      fun y hy hy' => (hv y hy hy').2 _ (hg.failed y hy hy') _⟩⟩
  intro y hy hy'
  obtain ⟨i,hi⟩ := hg.todo y hy hy'
  exact ⟨i,by simp [hu y hy hy',hi]⟩

theorem Loaded.single (ht : Loaded M U R A r h t)
    (hc : Control n D E K U) (hs : Apart k A)
    (hh : h+m ≤ k+1) (hm : r ≤ m) (hd : h+D ≤ m+1)
    (hl : c ∉ l) (hp : c ∉ F)
    (ha : Plan M U (Buffered R A F l r m) a)
    (hb : Plan M U (Buffered R A (insert c F) l r m) b) :
    Plan M U (Buffered R A F (c::l) r m) (blend t a b) := by
  have h₁ (g) (hg : Buffered R A (insert c F) l r m g) : Buffered R A F l r m g :=
    ⟨hg.old,hg.still,hg.todo,fun y hy h => hg.failed y hy (mem_insert_of_mem h)⟩
  by_cases hx : c ∈ A
  · obtain ⟨f,hf,hr,hsplit⟩ := ht c hx
    have he := hf.enroll hr hx hl hp hs hh hm
    have hlift (g) (hg : Buffered R A F l r m g) (hn : Whole g (pick c)) :
        Buffered R A F (c::l) r m g := by
      refine ⟨hg.old,hg.still,?_,hg.failed⟩
      intro y hy hh
      rcases List.mem_cons.mp hh with rfl|hh
      · exact hn
      exact hg.todo _ hy hh
    refine Plan.branch (c:=c) hc.law hsplit hf.legal hf.loop
      (hlift _ he.1 ⟨1,by simp [hf.one]⟩) ?_ ?_ ha hb
    · intro g hg
      exact hlift _ (he.2 g hg _) ⟨0,by simp [hf.one]⟩
    intro g hg hb
    have hu := hb.failed c hx (mem_insert_self ..)
    exact ⟨hlift _ (h₁ _ hb) hu.2,hf.separation hc hg hu.1 hd⟩
  have h₂ (g) (hg : Buffered R A F l r m g) : Buffered R A F (c::l) r m g :=
    ⟨hg.old,hg.still,fun y hy h => hg.todo _ hy ((List.mem_cons.mp h).resolve_left
      fun he => hx (he ▸ hy)),hg.failed⟩
  exact (ha.weaken fun g _ => h₂ g).blend t (hb.weaken fun g _ h => h₂ g (h₁ _ h))

theorem Loaded.sequence (ht : Loaded M U R A r h t)
    (hc : Control n D E K U) (hs : Apart k A)
    (hh : h+m ≤ k+1) (hm : r ≤ m) (hd : h+D ≤ m+1)
    (endgame : ∀ Y, Plan M U (Buffered R A Y [] r m) (P Y))
    (l : List (Site n)) (hl : l.Nodup) (hf : ∀ y ∈ l, y ∉ F) :
    Plan M U (Buffered R A F l r m) (coins t l (fun G => P (F ∪ G))) := by
  induction l generalizing F with
  | nil => rw [coins_nil,union_empty]; exact endgame _
  | cons x l ih =>
    obtain ⟨hx,hn⟩ := List.nodup_cons.mp hl
    have hv : ∀ y ∈ l, y ∉ F := fun y hy => hf y (List.mem_cons_of_mem _ hy)
    rw [coins_cons]
    refine ht.single hc hs hh hm hd hx (hf _ (List.mem_cons_self ..)) (ih hn hv) ?_
    simp only [insert_eq_union]
    exact ih hn fun y hy => by
      have hne : y ≠ x := fun he => hx (he ▸ hy)
      simp [hne,hv y hy]

theorem Loaded.release (ht : Loaded M U R A r h t)
    (hc : Control n D E K U) (hs : Apart k A)
    (hh : h+m ≤ k+1) (hm : r ≤ m) (hd : h+D ≤ m+1)
    (endgame : ∀ Y, Plan M U (Buffered R A Y [] r m) (P Y)) :
    Plan M U (Region R A r) (coins t univ.toList P) := by
  have he := ht.sequence (F:=∅) hc hs hh hm hd endgame univ.toList
    (nodup_toList _) (by simp)
  simp only [empty_union] at he
  exact he.weaken fun _ _ hg =>
    ⟨hg.old,fun y hy => ⟨hg.still y hy,hg.todo y hy (by simp)⟩⟩

end QXY.Rings
