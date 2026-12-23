module

public import QXY.Stage
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A whole level of the random mask process, including the new distance relation. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Ray

variable {n j : ℕ} {s : Roads n j} {X A F : Finset (Site n)} {L : List (Site n)}
  {M : Medium n} {P : Finset (Site n) → ℝ}

def Base (s : Roads n j) (X : Finset (Site n)) (f : Plane → ℝ) :=
  Flat s f ∧ pins X (radius j) f

def Continue (M : Medium n) (P : Finset (Site n) → ℝ) (j : ℕ) :=
  ∀ (s : Roads n j) X, Wins M (Base s X) (P X)

theorem end_book (hh : huge n j) (s : Roads n j) (ha : A ⊆ leaders j X)
    (hf : F ⊆ leaders j X) (h : Continue M P (j+1)) :
    Wins M (Book s X A F []) (P (remain j X F)) := by
  have hA : Spread j A := fun _ hu _ hv => spread j X _ (ha hu) _ (ha hv)
  refine (h (close s hh hA) (remain j X F)).weaken fun f _ hg =>
    ⟨hg.1.old,?_,?_,?_,by simp⟩
  · exact fun y hy => (hg.2 _ (untouched_sub j X F hy)).shrink (by rw [radius_succ]; omega)
  · intro y hy z hz
    exact hg.1.near (show over A z by rw [over,hz]; exact hy)
  intro y hy
  exact (hg.2 _ (failed_member (hf hy) hy)).shrink (by
    have := radius_pos j
    rw [radius_succ]
    omega)

theorem step_list (hh : huge n j) (s : Roads n j) (h : Continue M P (j+1))
    (ha : A ⊆ leaders j X) (hf : F ⊆ leaders j X)
    (hl : ∀ y ∈ L, y ∈ leaders j X ∧ y ∉ A ∧ y ∉ F) (hn : L.Nodup) :
    Wins M (Book s X A F L) (roll L (fun G => P (remain j X (F ∪ G)))) := by
  induction L generalizing A F with
  | nil =>
    rw [roll_nil,union_empty]
    exact end_book hh s ha hf h
  | cons c L ih =>
    obtain ⟨hc,hn⟩ := List.nodup_cons.mp hn
    obtain ⟨hm,he,hg⟩ := hl c (List.mem_cons_self ..)
    have ha₀ : ∀ y ∈ A, y ∈ leaders j X ∧ c ≠ y :=
      fun _ hy => ⟨ha hy,fun e => he (e.symm ▸ hy)⟩
    have hf₀ : ∀ y ∈ F, y ∈ leaders j X ∧ c ≠ y :=
      fun _ hy => ⟨hf hy,fun e => hg (e.symm ▸ hy)⟩
    have hl₀ : ∀ y ∈ L, y ∈ leaders j X ∧ c ≠ y :=
      fun y hy => ⟨(hl y (List.mem_cons_of_mem _ hy)).1,fun e => hc (e.symm ▸ hy)⟩
    have h₁ : ∀ y ∈ L, y ∈ leaders j X ∧ y ∉ insert c A ∧ y ∉ F := by
      intro y hy
      obtain ⟨hu,hv,hw⟩ := hl y (List.mem_cons_of_mem _ hy)
      exact ⟨hu,by simp [hv,Ne.symm (hl₀ y hy).2],hw⟩
    have h₂ : ∀ y ∈ L, y ∈ leaders j X ∧ y ∉ A ∧ y ∉ insert c F := by
      intro y hy
      obtain ⟨hu,hv,hw⟩ := hl y (List.mem_cons_of_mem _ hy)
      exact ⟨hu,hv,by simp [hw,Ne.symm (hl₀ y hy).2]⟩
    rw [roll_cons]
    refine release_leader (admit_book s hm ha₀ hf₀ hl₀)
      (ih (insert_subset hm ha) hf h₁ hn) ?_
    have eq : (fun G => P (remain j X (F ∪ insert c G))) =
        (fun G : Finset (Site n) => P (remain j X (insert c F ∪ G))) := by
      funext G
      rw [insert_eq_union]
    rw [eq]
    exact ih ha (insert_subset hm hf) h₂ hn

def nextMask (j : ℕ) (X : Finset (Site n)) : Mean (Finset (Site n)) :=
  (roll (leaders j X).toList).map (remain j X)

theorem step_all (hh : huge n j) (h : Continue M P (j+1)) :
    Continue M (fun X => nextMask j X P) j := by
  intro s X
  have hv := step_list (A := ∅) (F := ∅) (X := X) (L := (leaders j X).toList)
    hh s h (empty_subset _) (empty_subset _) (by simp) (nodup_toList _)
  simp only [empty_union] at hv
  refine hv.weaken fun f hf hg => ⟨hg.past,?_⟩
  intro y hy
  rcases covered_or j hy with hr|⟨c,hc,he⟩
  · exact hg.rest y hr
  exact (hg.left c (mem_toList.mpr hc)).covers hf (by omega)

def completion (n : ℕ) : ℕ → ℕ → Finset (Site n) → ℝ
  | 0, _, X => if X = ∅ then 1 else 0
  | k+1, j, X => nextMask j X (completion n k (j+1))

theorem complete_game (k j : ℕ) (hh : huge n (j+k)) (M : Medium n) :
    Continue M (completion n k j) j := by
  induction k generalizing j with
  | zero =>
    intro s X
    rw [completion]
    split
    · next he =>
      subst X
      exact ⟨side n,by unfold side; omega,game_end M s (fun _ hf => ⟨hf,by simp [pins]⟩)⟩
    exact ⟨1,by decide,game_zero _ _ _⟩
  | succ k ih =>
    exact step_all (huge_mono hh (by omega)) (ih (j+1) (by rwa [show j+1+k=j+(k+1) by omega]))

def success (k : ℕ) (B : Finset (Site n)) :=
  roll (univ : Finset (Site n)).toList (fun F => completion n k 0 (B ∪ F))

def Boundary (B : Finset (Site n)) (a : Stream n → ℝ) :=
  ∀ f, Direction n f → (∀ x, Whole f x) → (∀ c ∈ B, StillAt f c 2) → Period a (curl n f)

theorem release_score {k : ℕ} {a : Stream n → ℝ} {B : Finset (Site n)}
    (hh : huge n k) (ha : Density M.w a) (hb : Boundary B a) :
    success k B * count M.w M.W a 0 ≤ score M.w M.W a := by
  have h₁ : ∀ X, Wins M (pins X 2) (completion n k 0 X) := by
    intro X
    have hk : huge n (0+k) := by simpa
    refine (complete_game k 0 hk M (streets n) X).weaken fun f _ h => ?_
    exact fun x hx => (h.2 x hx).shrink (by decide)
  obtain ⟨_,_,h⟩ := boot (univ : Finset (Site n)).toList (nodup_toList _) B _ h₁
  refine h a ha fun f hf _ hs => hb f hf ?_ (fun x hx => (hs.1 x hx).1)
  intro x
  exact whole_lift hf (hs.2 (project n x) (by simp)).2 rfl

end QXY.Ray
