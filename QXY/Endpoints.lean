module

public import QXY.Low
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! First algebraic point and last boundary of the high-temperature set. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY

open Filter Topology

theorem two_edges {E : Set ℝ} (ho : IsOpen E) {a b : ℝ}
    (ha : 0 < a) (hi : ∀ β, 0 < β → β ≤ a → β ∈ E) (lo : ∀ β ≥ b, β ∉ E) :
    ∃ u v : ℝ, a < u ∧ u ≤ v ∧ v ≤ b ∧
      (∀ β, 0 < β → β < u → β ∈ E) ∧ u ∉ E ∧
      (∀ β ≥ v, β ∉ E) ∧ (∀ s < v, ∃ β, s < β ∧ β < v ∧ β ∈ E) := by
  let A := Set.Ici a ∩ Eᶜ
  have h : a ∈ E := hi a ha le_rfl
  have hb : a < b := lt_of_not_ge (fun he => lo a he h)
  have ne : E.Nonempty := ⟨_,h⟩
  have hu : ∀ x ∈ E, x ≤ b := fun x hx => le_of_not_gt (fun hh => lo x hh.le hx)
  have bu : BddAbove E := ⟨b,hu⟩
  have lower : BddBelow A := ⟨a,fun _ hx => hx.1⟩
  have mem : sInf A ∈ A :=
    (isClosed_Ici.inter ho.isClosed_compl).csInf_mem ⟨b,hb.le,lo b le_rfl⟩ lower
  have hg : ∀ x ∈ E, x < sSup E := by
    intro x hx
    obtain ⟨ε,he,hε⟩ := Metric.isOpen_iff.mp ho x hx
    have hm : x+ε/2 ∈ E := by
      apply hε
      rw [Metric.mem_ball,Real.dist_eq,add_sub_cancel_left,abs_of_pos (by positivity)]
      linarith
    exact lt_of_lt_of_le (by linarith) (le_csSup bu hm)
  have hs : ∀ x ≥ sSup E, x ∉ E := fun x hx he => (hg x he).not_ge hx
  refine ⟨sInf A,sSup E,lt_of_le_of_ne mem.1 (fun he => mem.2 (he ▸ h)),
    csInf_le lower ⟨(hg _ h).le,hs _ le_rfl⟩,csSup_le ne hu,?_,mem.2,hs,?_⟩
  · intro β hβ ht
    by_cases he : β ≤ a
    · exact hi β hβ he
    exact by_contra fun hn => ht.not_ge (csInf_le lower ⟨le_of_not_ge he,hn⟩)
  intro s hlt
  obtain ⟨β,hβ,hsβ⟩ := exists_lt_of_lt_csSup ne hlt
  exact ⟨β,hsβ,hg β hβ,hβ⟩

end QXY
