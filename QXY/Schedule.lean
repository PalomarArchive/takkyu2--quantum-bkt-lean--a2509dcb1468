module

public import QXY.ClockSum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Event times and a deterministic tie order. Beyond the grid range use an evenly spaced schedule. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Ray

variable {I : Type} {d l : ℕ}

def stamp (s : Slot d) (i : Fin s.1) : ℝ :=
  if s.1 ≤ d then ((s.2 i).val:ℝ) / ticks d else (i.val:ℝ) / s.1

theorem stamp_nn (s : Slot d) (i : Fin s.1) : 0 ≤ stamp s i := by
  unfold stamp
  split <;> positivity

theorem stamp_lt (s : Slot d) (i : Fin s.1) : stamp s i < 1 := by
  have h : 0 < s.1 := lt_of_le_of_lt (Nat.zero_le _) i.isLt
  have ht := NeZero.pos (ticks d)
  unfold stamp
  split
  · rw [div_lt_iff₀ (by positivity),one_mul]
    exact_mod_cast (s.2 i).isLt
  rw [div_lt_iff₀ (by positivity),one_mul]
  exact_mod_cast i.isLt

structure Event (I : Type) where
  time : ℝ
  label : I
  idx : ℕ

variable [Fintype I]

def serial (x : Event I) : ℝ ×ₗ (Fin (Fintype.card I) ×ₗ ℕ) :=
  toLex (x.time,toLex (Fintype.equivFin I x.label,x.idx))

theorem serial_inj : Function.Injective (serial (I := I)) := by
  rintro ⟨s,a,i⟩ ⟨t,b,k⟩ h
  simp [serial] at h
  simp [h]

instance eventOrder : LinearOrder (Event I) := LinearOrder.lift' serial serial_inj

theorem time_mono {x y : Event I} (h : x ≤ y) : x.time ≤ y.time := by
  have ht : serial x ≤ serial y := h
  exact (Prod.Lex.le_iff.mp ht).elim le_of_lt (fun he => he.1.le)

theorem time_strict {x y : Event I} (h : x.time < y.time) : x < y :=
  show serial x < serial y from Prod.Lex.lt_iff.mpr (Or.inl h)

abbrev Cards (s : Schedule d I) := (i : I) × Fin (s i).1

omit [Fintype I] in
def toEvent (s : Schedule d I) (p : Cards s) : Event I :=
  ⟨stamp (s p.1) p.2,p.1,p.2.val⟩

omit [Fintype I] in
theorem toEvent_inj (s : Schedule d I) : Function.Injective (toEvent s) := by
  rintro ⟨a,i⟩ ⟨b,k⟩ h
  have h₁ : a = b := congrArg Event.label h
  subst b
  have h₂ : i.val = k.val := congrArg Event.idx h
  rw [Fin.ext h₂]

def events (s : Schedule d I) := univ.image (toEvent s)

def timeList (s : Schedule d I) : List (Event I) := (events s).sort (· ≤ ·)

def reading (s : Schedule d I) := (timeList s).map Event.label

theorem card_events (s : Schedule d I) : (events s).card = volumeOf (fun i => (s i).1) := by
  rw [events,card_image_of_injective _ (toEvent_inj s),card_univ,Fintype.card_sigma]
  simp [volumeOf]

theorem timeList_length (s : Schedule d I) :
    (timeList s).length = volumeOf (fun i => (s i).1) := by
  rw [timeList,length_sort,card_events]

theorem reading_length (s : Schedule d I) :
    (reading s).length = volumeOf (fun i => (s i).1) := by
  rw [reading,List.length_map,timeList_length]

theorem timeList_strict (s : Schedule d I) : (timeList s).Pairwise (· < ·) :=
  (sortedLT_sort (events s)).pairwise

theorem timeList_order {s : Schedule d I} {l : ℕ} {f : Fin l → Event I}
    (hk : volumeOf (fun i => (s i).1) = l) (hf : StrictMono f) (hm : ∀ i, f i ∈ events s) :
    timeList s = List.ofFn f := by
  have he := orderEmbOfFin_unique ((card_events s).trans hk) hm hf
  rw [he]
  apply List.ext_getElem
  · rw [List.length_ofFn,timeList_length,hk]
  intro i hi hi'
  rw [List.getElem_ofFn]
  exact (orderEmbOfFin_apply (events s) ((card_events s).trans hk) ⟨i,by simpa using hi'⟩).symm

end QXY.Ray
