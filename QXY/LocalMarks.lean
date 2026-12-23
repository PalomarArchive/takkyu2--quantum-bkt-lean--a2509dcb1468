module

public import QXY.Tray
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Only the markings, not the unmarked times, determine the retained star. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Mark

open QXY.Ray QXY.Rough
variable {m n d : ℕ} {x : Site n} {a : Arc n} {σ τ : State m n}

variable {s t : Frame n d}

theorem event_at {I : Type} [Fintype I] {u : Event I} {r r' : Schedule d I}
    (h : r u.label = r' u.label) (hu : u ∈ events r) : u ∈ events r' := by
  obtain ⟨⟨a,i⟩,_,rfl⟩ := mem_image.mp hu
  change r a = r' a at h
  have he (b : Slot d) (j : Fin b.1) (hb : r' a = b) :
      Event.mk (stamp b j) a j.val ∈ events r' := by
    subst b
    exact mem_image.mpr ⟨⟨a,j⟩,mem_univ _,rfl⟩
  exact he _ i h.symm

theorem labeled_congr (P : TypeArc n → Prop) (h : ∀ i, P i → s i = t i) :
    (events s).filter (fun u => P u.label) = (events t).filter (fun u => P u.label) := by
  ext u
  rw [mem_filter,mem_filter]
  exact ⟨fun hu => ⟨event_at (h _ hu.2) hu.1,hu.2⟩,
    fun hu => ⟨event_at (h _ hu.2).symm hu.1,hu.2⟩⟩

variable (v : Tray n d) (r r' : Script n d)

theorem chosen_pack (x : Site n) :
    chosen x (pack v r) = chosen x (pack v r') := by
  unfold chosen
  refine congrArg _ (labeled_congr (fun u => markAt x u.1 u.2) ?_)
  rintro ⟨a,k⟩ h
  exact dark v r (show k ≠ clear by
    intro hk; subst k; simp [markAt,clear] at h) a r'

theorem base_pack (σ τ : State m n) (x : Site n) :
    base σ τ x (pack v r) = base σ τ x (pack v r') := by
  rw [base,base,chosen_pack v r r']

theorem guard_pack (σ τ : State m n) (x : Site n) :
    guarded σ τ x (pack v r) ↔ guarded σ τ x (pack v r') := by
  unfold guarded unlit darkAt
  have h (a : Arc n) : ∑ k ∈ univ.erase clear, (pack v r (a,k)).1 =
      ∑ k ∈ univ.erase clear, (pack v r' (a,k)).1 := by
    exact sum_congr rfl fun k hk => by rw [dark v r (mem_erase.mp hk).1 a r']
  simp only [h]

theorem spot_pack (h : Agree x r r') :
    spot x (pack v r) = spot x (pack v r') := by
  simp only [spot,inc,cloud,filter_image]
  refine congrArg _ (labeled_congr (fun u => hit x u.1) ?_)
  rintro ⟨a,k⟩ ha
  by_cases he : k = clear
  · subst k; exact h a ha
  exact dark v r he a r'

end QXY.Mark
