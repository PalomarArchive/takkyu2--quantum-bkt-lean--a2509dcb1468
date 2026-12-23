module

public import QXY.Schedule
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Relabeling timestamps by occurrences in a word. Injective primary times induce a common permutation. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Ray

variable {I : Type} {d l : ℕ}

theorem rank_times (t : Times d l) (h : Function.Injective t) :
    ∃ e : Equiv.Perm (Fin l), StrictMono (t ∘ e) := by
  let A := univ.image t
  have hc : A.card = l := by rw [card_image_of_injective _ h,card_univ,Fintype.card_fin]
  have hm : ∀ i, ∃ j, t j = A.orderEmbOfFin hc i := by
    intro i
    obtain ⟨j,_,hj⟩ := mem_image.mp (A.orderEmbOfFin_mem hc i)
    exact ⟨j,hj⟩
  choose f hf using hm
  have he : t ∘ f = A.orderEmbOfFin hc := funext hf
  have hi : Function.Injective f := Function.Injective.of_comp (f := t)
    (by rw [he]; exact (A.orderEmbOfFin hc).injective)
  refine ⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hi,rfl⟩),?_⟩
  change StrictMono (t ∘ f)
  rw [he]
  exact (A.orderEmbOfFin hc).strictMono

variable [DecidableEq I]

def occurrences (u : Fin l → I) : Fin l ≃ ((i : I) × Fin (hits u i)) :=
  (Equiv.sigmaFiberEquiv u).symm.trans (Equiv.sigmaCongrRight fun i =>
    Fintype.equivFinOfCardEq (show Fintype.card {x // u x = i} = hits u i from
      Fintype.card_subtype _))

theorem occurrence_label (u : Fin l → I) (i : Fin l) : (occurrences u i).1 = u i := rfl

def allot (d : ℕ) (u : Fin l → I) : Times d l ≃ Timed d (hits u) :=
  ((occurrences u).arrowCongr (Equiv.refl (Fin (ticks d)))).trans
    (Equiv.piCurry (fun (i : I) (_ : Fin (hits u i)) => Fin (ticks d)))

def record (u : Fin l → I) (t : Times d l) : Schedule d I :=
  assign d I ⟨hits u,allot d u t⟩

theorem allot_at (u : Fin l → I) (t : Times d l) (i : Fin l) :
    allot d u t (occurrences u i).1 (occurrences u i).2 = t i := by
  change t ((occurrences u).symm (occurrences u i)) = _
  rw [Equiv.symm_apply_apply]

variable [Fintype I]

def labeled (u : Fin l → I) (t : Times d l) (i : Fin l) :=
  toEvent (record u t) (occurrences u i)

theorem primary_time (u : Fin l → I) (t : Times d l) (h : l ≤ d) (i : Fin l) :
    (labeled u t i).time = ((t i).val:ℝ) / ticks d := by
  have h₁ := (le_volume (hits u) (u i)).trans ((hits_volume u).le.trans h)
  change (stamp (record u t (occurrences u i).1) (occurrences u i).2) = _
  have hl : (record u t (occurrences u i).1).1 ≤ d := h₁
  unfold stamp
  rw [ite_eq_left hl]
  change ((allot d u t (occurrences u i).1 (occurrences u i).2).val:ℝ) / ticks d = _
  rw [allot_at]

theorem ranked_reading (u : Fin l → I) (t : Times d l) (h : l ≤ d)
    (e : Equiv.Perm (Fin l)) (he : StrictMono (t ∘ e)) :
    reading (record u t) = List.ofFn (u ∘ e) := by
  have hm : StrictMono (labeled u t ∘ e) := by
    intro i j hij
    apply time_strict
    simp only [Function.comp_apply,primary_time u t h]
    have ht := NeZero.pos (ticks d)
    apply div_lt_div_of_pos_right _ (by positivity)
    exact_mod_cast (show (t (e i)).val < (t (e j)).val from he hij)
  have hv : ∀ i, (labeled u t ∘ e) i ∈ events (record u t) :=
    fun i => mem_image.mpr ⟨occurrences u (e i),mem_univ _,rfl⟩
  have hk : volumeOf (fun a => (record u t a).1) = l := hits_volume u
  rw [reading,timeList_order hk hm hv,List.map_ofFn]
  rfl

theorem ordered_sum (g : List I → ℝ) (t : Times d l) (hd : l ≤ d)
    (ht : Function.Injective t) :
    ∑ u : Fin l → I, g (reading (record u t)) = ∑ u : Fin l → I, g (List.ofFn u) := by
  obtain ⟨e,he⟩ := rank_times t ht
  simp only [ranked_reading _ t hd e he]
  exact (e.symm.arrowCongr (Equiv.refl I)).sum_comp (fun u => g (List.ofFn u))

end QXY.Ray
