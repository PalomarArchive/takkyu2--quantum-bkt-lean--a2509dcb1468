module

public import QXY.MarkGrid
public import QXY.FieldPath
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Counting the incident stars at a fixed site for arbitrary labels. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Mark

open QXY.Ray QXY.Rough
variable {m n d : ℕ} {x : Site n} {a : Arc n} {σ τ : State m n}

variable {s t : Frame n d}

theorem spot_eq (h : Separate s) (x : Site n) :
    (spot x s).card = ∑ a ∈ near x, nAt s a := by
  let f (w : Moment n) : ℕ := if hit x w.2 then 1 else 0
  have he : (spot x s).card = ∑ w ∈ cloud Prod.fst s, f w := by
    simp only [spot,inc,f,← sum_filter,sum_const,smul_eq_mul,mul_one]
  rw [he,cloud,sum_image (h.inj Prod.fst),events,sum_image (toEvent_inj s).injOn,
    Fintype.sum_sigma,Fintype.sum_prod_type]
  have hn : near x = univ.filter (hit x) := by ext a; simp [mem_near]
  rw [hn,sum_filter]
  refine sum_congr rfl fun a _ => ?_
  by_cases ha : hit x a <;> simp [f,markTime,toEvent,nAt,ha]

theorem spot_upper (x : Site n) (s : Frame n d) : (spot x s).card ≤ countNear x s := by
  have hh : (spot x s).card ≤
      ((events s).filter (fun u => hit x u.label.1)).card := by
    rw [spot,inc,cloud,filter_image]
    exact card_image_le
  refine hh.trans_eq ?_
  rw [show ((events s).filter (fun u => hit x u.label.1)).card =
      ∑ u ∈ events s, if hit x u.label.1 then (1:ℕ) else 0 by simp,
    events,sum_image (toEvent_inj s).injOn,Fintype.sum_sigma,Fintype.sum_prod_type]
  have hn : near x = univ.filter (hit x) := by ext a; simp [mem_near]
  rw [countNear,hn,sum_filter]
  refine sum_congr rfl fun a _ => ?_
  by_cases ha : hit x a <;> simp [toEvent,nAt,ha]

end QXY.Mark
