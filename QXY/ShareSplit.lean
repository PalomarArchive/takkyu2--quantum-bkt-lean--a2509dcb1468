module

public import QXY.ShareMatch
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Local retained and discarded terms. Collisions are resolved on the incident star only. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Weave

open QXY.Ray QXY.Rough QXY.Mark QXY.Polar QXY.Cascade QXY.Mosaic

variable {m n d : ℕ} {σ τ : State m n} {x : Site n} {a : Arc n} {b : Bool}
variable {s t : Frame n d} {u : Event (TypeArc n)} {E A : Finset (Moment n)} {j k l : ℕ}

variable (σ τ : State m n) (x : Site n) (s : Frame n d)

def original := bit (sorted σ τ x (spot x s)) * award σ τ x (spot x s) (chosen x s)
def discarded := max 0 (original σ τ x s - offered σ τ x s)
def combined := discarded σ τ x s + offered σ τ x s

theorem tagged_nn (A : Finset (Moment n)) : 0 ≤ tagged σ τ x A := Book.note_nn ..
theorem offered_nn : 0 ≤ offered σ τ x s :=
  mul_nonneg (mul_nonneg (bit_nn _) (tagged_nn ..)) (grants_nn ..)
theorem original_nn : 0 ≤ original σ τ x s :=
  mul_nonneg (bit_nn _) (award_nn ..)
theorem discarded_nn : 0 ≤ discarded σ τ x s := le_max_left ..
theorem combined_nn : 0 ≤ combined σ τ x s := add_nonneg (discarded_nn ..) (offered_nn ..)

theorem combined_max :
    combined σ τ x s = max (offered σ τ x s) (original σ τ x s) := by
  rw [combined,discarded,← max_add_add_right,zero_add,sub_add_cancel]

theorem combined_bound : combined σ τ x s ≤ Book.maximum := by
  rw [combined_max]
  apply max_le
  · exact (mul_le_of_le_one_right (mul_nonneg (bit_nn _) (tagged_nn ..))
      (grants_le ..)).trans ((mul_le_of_le_one_left (tagged_nn ..) (bit_le _)).trans
        ((Book.note_le (trust σ τ x).toCertified ..).trans (by norm_num [Book.maximum])))
  exact (mul_le_of_le_one_left (award_nn ..) (bit_le _)).trans
    (Book.share_bound (trust σ τ x).toCertified ..)

theorem combined_eq (hm : Size m) (hs : Separate s) (hb : balanced σ τ s) :
    combined σ τ x s = award σ τ x (spot x s) (chosen x s) := by
  rw [combined_max,original,bit_true (ordered_spot σ τ x hs),one_mul,
    max_eq_right (share_match hm hs hb)]

theorem discarded_le : discarded σ τ x s ≤ combined σ τ x s :=
  le_add_of_nonneg_right (offered_nn ..)

end QXY.Weave
