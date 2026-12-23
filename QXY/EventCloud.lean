module

public import QXY.HopPhase
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Forgetting the extra labels at distinct times preserves the midpoint of each jump. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Mark

open QXY.Ray

variable {m n d : ℕ} {x : Site n} {σ τ : State m n}

variable {I : Type} [Fintype I] {s : Schedule d I} {u v : Event I}

def markTime (p : I → Arc n) (u : Event I) : Moment n := (u.time,p u.label)

def cloud (p : I → Arc n) (s : Schedule d I) := (events s).image (markTime p)

def Separate (s : Schedule d I) := Set.InjOn (Event.time (I := I)) ↑(events s)

def changeAt (p : I → Arc n) (x : Site n) (s : Schedule d I) :=
  ∑ j, jump x (p j) * ((s j).1:ℝ)

def previous (p : I → Arc n) (x : Site n) (s : Schedule d I) (u : Event I) :=
  ∑ j, jump x (p j) * (earlier j (s j) u:ℝ)

theorem Separate.inj (h : Separate s) (p : I → Arc n) :
    Set.InjOn (markTime p) ↑(events s) :=
  fun _ hv _ hu e => h hv hu (congrArg Prod.fst e)

theorem Separate.order (h : Separate s) (hu : u ∈ events s) (hv : v ∈ events s) :
    v.time < u.time ↔ v < u :=
  ⟨time_strict,fun he => lt_of_le_of_ne (time_mono he.le) (fun et => he.ne (h hv hu et))⟩

theorem change_sum (p : I → Arc n) (x : Site n) (s : Schedule d I) :
    ∑ v ∈ events s, jump x (p v.label) = changeAt p x s := by
  rw [events,sum_image (toEvent_inj s).injOn,Fintype.sum_sigma]
  simp [changeAt,toEvent,mul_comm]

theorem previous_sum (p : I → Arc n) (x : Site n) (s : Schedule d I) (u : Event I) :
    ∑ v ∈ events s, bit (v < u)*jump x (p v.label) = previous p x s u := by
  rw [events,sum_image (toEvent_inj s).injOn,Fintype.sum_sigma,previous]
  refine sum_congr rfl fun j _ => ?_
  rw [earlier,preceding,← sum_boole,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_comm,bit]; congr 2

theorem advance_sum (m : ℕ) (p : I → Arc n) (x : Site n) (h : Separate s)
    (hu : u ∈ events s) :
    ∑ w ∈ inc x (cloud p s), advance m x (markTime p u) w =
      (previous p x s u - changeAt p x s/2 + jump x (p u.label)/2) / cap m := by
  have hs : ∑ v ∈ events s, bit (v = u) * jump x (p v.label) = jump x (p u.label) := by
    rw [sum_eq_single_of_mem u hu (fun v _ hv => by rw [bit_false hv,zero_mul]),bit_true rfl,one_mul]
  rw [inc,sum_subset (filter_subset ..) (fun w hw hn => by
    rw [advance,jump_zero (show ¬hit x w.2 from fun hh => hn (mem_filter.mpr ⟨hw,hh⟩)),
      mul_zero,zero_div]),cloud,sum_image (h.inj p)]
  rw [← previous_sum,← change_sum,← hs]
  rw [sum_div,sum_div,← sum_sub_distrib,← sum_add_distrib,sum_div]
  refine sum_congr rfl fun v hv => ?_
  have he : (markTime p v).1 = (markTime p u).1 ↔ v = u :=
    ⟨h hv hu,fun e => by rw [e]⟩
  rw [advance,he]
  change (bit (v.time < u.time) - 1/2 + bit (v = u)/2) * jump x (p v.label) / cap m = _
  rw [h.order hu hv]; ring

end QXY.Mark
