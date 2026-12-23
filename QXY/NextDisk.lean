module

public import QXY.Basin
public import QXY.Plates
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Simultaneous release on one separated family, with an arbitrary continuation value. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Dipole

open QXY.Ray

variable {n j : ℕ} {s : Roads n j} {X A F : Finset (Site n)} {L : List (Site n)}
  {Z : Zone n} {K : Mask n} {ρ : Finset (Site n) → ℝ}

def Box (P : Stream n) (K : Mask n) (j : ℕ) (X : Finset (Site n)) : Rule n :=
  fun k f => Closed K (via P k f) ∧ pegs P X (radius j) k f

def Next (Z : Zone n) (K : Mask n) (j : ℕ) (X : Finset (Site n)) (ρ : Finset (Site n) → ℝ) :=
  ∀ A ⊆ leaders j X, ∀ F ⊆ leaders j X,
    Succeed Z (Box Z.P (deeper K j A) (j+1) (remain j X F)) (ρ (remain j X F))

theorem end_ledger (ha : A ⊆ leaders j X) (hf : F ⊆ leaders j X) (h : Next Z K j X ρ) :
    Succeed Z (Ledger Z.P K j X A F []) (ρ (remain j X F)) := by
  refine (h A ha F hf).weaken fun k f hg =>
    ⟨fun e he => hg.1 e (.inl he),?_,?_,?_,by simp⟩
  · exact fun y hy => (hg.2 _ (untouched_sub j X F hy)).shrink (by rw [radius_succ]; omega)
  · exact fun y hy e he => hg.1 e (.inr ⟨y,hy,he⟩)
  intro y hy
  exact (hg.2 _ (failed_member (hf hy) hy)).shrink (by
    have := radius_pos j
    rw [radius_succ]
    omega)

theorem release_list (hs : Respects K s) (h : Next Z K j X ρ)
    (ha : A ⊆ leaders j X) (hf : F ⊆ leaders j X)
    (hl : ∀ y ∈ L, y ∈ leaders j X ∧ y ∉ A ∧ y ∉ F) (hn : L.Nodup) :
    Succeed Z (Ledger Z.P K j X A F L) (roll L (fun G => ρ (remain j X (F ∪ G)))) := by
  induction L generalizing A F with
  | nil =>
    rw [roll_nil,union_empty]
    exact end_ledger ha hf h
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
    refine free_center (clear_ledger Z.P hs hm ha₀ hf₀ hl₀)
      (ih (insert_subset hm ha) hf h₁ hn) ?_
    have eq : (fun G => ρ (remain j X (F ∪ insert c G))) =
        (fun G : Finset (Site n) => ρ (remain j X (insert c F ∪ G))) := by
      funext G
      rw [insert_eq_union]
    rw [eq]
    exact ih ha (insert_subset hm hf) h₂ hn

theorem release_all (hs : Respects K s) (h : Next Z K j X ρ) :
    Succeed Z (Box Z.P K j X) (nextMask j X ρ) := by
  have hv := release_list (A := ∅) (F := ∅) (X := X) (L := (leaders j X).toList)
    hs h (empty_subset _) (empty_subset _) (by simp) (nodup_toList _)
  simp only [empty_union] at hv
  refine hv.weaken fun _ _ hg => ⟨hg.past,?_⟩
  intro y hy
  rcases covered_or j hy with hr|⟨c,hc,he⟩
  · exact hg.rest y hr
  exact (hg.left c (mem_toList.mpr hc)).covers Z.whole (by omega)

end QXY.Dipole
