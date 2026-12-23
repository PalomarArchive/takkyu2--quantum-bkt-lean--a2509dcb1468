module

public import QXY.GrantBill
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The word test bounds the discarded weight even in the presence of simultaneous events. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Weave

open QXY.Ray QXY.Rough QXY.Mark QXY.Polar QXY.Cascade QXY.Mosaic

variable {m n d : ℕ} {σ τ : State m n} {x : Site n} {a : Arc n} {b : Bool}
variable {s t : Frame n d} {u : Event (TypeArc n)} {E A : Finset (Moment n)} {j k l : ℕ}
variable {w : List (Arc n)} {c : ℝ}

theorem award_earned (hm : Size m) (hi : Interior σ τ x) :
    (1-(program σ τ x).fee (localCount x (book s))) * original σ τ x s ≤
      tagged σ τ x (chosen x s) := by
  rw [original,localCount_eq]
  by_cases hx : sorted σ τ x (spot x s)
  · rw [bit_true hx,one_mul]
    obtain ⟨t,ht⟩ := hx
    apply le_trans _ ((trust σ τ x).income_share ht (hi.level hm) _)
    exact mul_le_mul_of_nonneg_right (sub_le_sub_left
      ((program σ τ x).fee_step (spot_upper x s)) _) (award_nn ..)
  rw [bit_false hx,zero_mul,mul_zero]
  exact tagged_nn ..

theorem stable_payment (hm : Size m) (h : Stable σ τ x (book s)) (hu : deficit σ τ x (book s) < 1) :
    discarded σ τ x s ≤ deficit σ τ x (book s) * combined σ τ x s := by
  have hs : original σ τ x s ≤ combined σ τ x s := by
    rw [combined_max]; exact le_max_right ..
  have he := mul_le_mul_of_nonneg_right (award_earned (s:=s) hm h.1) (grants_nn σ τ x s)
  have hv := missed_grants h hu
  have ht := mul_le_mul_of_nonneg_left hs (deficit_nn σ τ x (book s))
  rw [discarded]
  apply max_le (mul_nonneg (deficit_nn ..) (combined_nn ..))
  apply le_trans _ ht
  rw [offered,bit_true h.1,one_mul]
  have hp : 0 ≤ (program σ τ x).fee (localCount x (book s)) := (Real.exp_pos _).le
  have hh := mul_nonneg hp (sub_nonneg.mpr (grants_le σ τ x s))
  unfold deficit
  linarith only [he,mul_le_mul_of_nonneg_right hv (original_nn σ τ x s),
    mul_nonneg hh (original_nn σ τ x s)]

theorem local_payment (hm : Size m) (σ τ : State m n) (x : Site n) (s : Frame n d) :
    discarded σ τ x s ≤ (cost m n).value σ τ (book s) x * combined σ τ x s := by
  change _ ≤ (if Stable σ τ x (book s) then min 1 (deficit σ τ x (book s)) else 1) * _
  split
  next h =>
    rcases lt_or_ge (deficit σ τ x (book s)) 1 with he|he
    · rw [min_eq_right he.le]; exact stable_payment hm h he
    rw [min_eq_left he,one_mul]; exact discarded_le ..
  rw [one_mul]; exact discarded_le ..

end QXY.Weave
