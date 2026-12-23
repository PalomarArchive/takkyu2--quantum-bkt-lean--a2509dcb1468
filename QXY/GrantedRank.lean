module

public import QXY.GrantedTime
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! No selected site leaves the physical 95 percent strip, even beyond the final table order. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Weave

open QXY.Ray QXY.Rough QXY.Mark QXY.Polar QXY.Cascade QXY.Mosaic

variable {m n d : ℕ} {σ τ : State m n} {x : Site n} {a : Arc n} {b : Bool}
variable {s t : Frame n d} {u : Event (TypeArc n)} {E A : Finset (Moment n)} {j k l : ℕ}
theorem star_error (h : grants σ τ x s ≠ 0) (hu : u ∈ events s) :
    |Mark.previous Prod.fst x s u - changeAt Prod.fst x s * u.time| ≤
      4*space σ τ x s+darkLimit x s := by
  have he : |∑ a, jump x a * (∑ k, flowError s u a k)| ≤ 4*space σ τ x s+darkLimit x s := by
    have hv : |∑ a, jump x a*night s u a| ≤ darkLimit x s := by
      rw [jump_split,abs_le]
      constructor <;> linarith [granted_dark x hu true,granted_dark x hu false]
    have he (a : Arc n) : ∑ k, flowError s u a k = flowError s u a clear+night s u a :=
      (add_sum_erase _ _ (mem_univ clear)).symm
    simp_rw [he,mul_add,sum_add_distrib]
    exact (abs_add_le ..).trans (add_le_add (granted_clear h hu) hv)
  rw [Mark.previous,changeAt,sum_mul,← sum_sub_distrib,Fintype.sum_prod_type]
  simpa only [flowError,mul_sum,mul_sub,mul_assoc] using he


theorem hop_strip (hs : Separate s) (hb : balanced σ τ s) (hq : grants σ τ x s ≠ 0) :
    ∀ w ∈ spot x s, |(fieldAt σ τ x).atHop w (spot x s)| ≤ 95/100 := by
  intro w hw
  obtain ⟨hw',hh⟩ := mem_filter.mp hw
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hw'
  rw [fieldAt,Book.up_hop,spot,phase_hop Prod.fst hs hu hh (hb x),abs_div,abs_of_pos (cap_pos _),
    div_le_iff₀ (cap_pos _)]
  have he := star_error hq hu
  have ht := reach_linear σ τ x (time_range hu).1 (time_range hu).2.le
  rw [← hb x,add_sub_cancel_left] at ht
  unfold space darkLimit at he
  rw [abs_le] at he ht ⊢
  constructor <;> linarith [bit_le (x = src u.label.1),bit_nn (x = src u.label.1),
    show cap m = spin m+1/2 by rfl]

def sorted (σ τ : State m n) (x : Site n) (E : Finset (Moment n)) :=
  ∃ t, Chronology (fieldAt σ τ x) E t (fun u => jump x u.2)

theorem ordered_spot (σ τ : State m n) (x : Site n) (hs : Separate s) :
    sorted σ τ x (spot x s) :=
  Book.up_time (incident_chronology Prod.fst hs σ τ x)

end QXY.Weave
