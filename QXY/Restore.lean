module

public import QXY.MarkBridge
public import QXY.MarkedSite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Restore the unfiltered average on every separate balanced calendar. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Mark

open QXY.Ray QXY.Rough QXY.Pulse
variable {m n d : ℕ} {x : Site n} {a : Arc n} {σ τ : State m n}

variable {s t : Frame n d}

theorem total_raw (hm : Polar.Tall m) (h : Separate s) (hb : balanced σ τ s) (x : Site n) :
    total σ τ x s = raw σ τ x (spot x s) (chosen x s) := by
  rw [total,spoil,max_eq_right,sub_add_cancel]
  apply sub_nonneg.mpr
  by_cases hi : Polar.InsideMeter σ τ x
  · by_cases hq : quota σ τ x s = 0
    · rw [ready,hq,mul_zero]
      exact raw_nn ..
    have hl := licensed hm h hb hi hq
    refine (mul_le_of_le_one_right (base_nn ..) (quota_le ..)).trans ?_
    rw [base,bit_true hi,one_mul]
    exact raw_over _ _ _ _ _ hl
  rw [ready,base,bit_false hi,zero_mul,zero_mul]
  exact raw_nn ..

def measured (σ τ : State m n) (s : Frame n d) :=
  (∏ x, total σ τ x s) * bit (balanced σ τ s)

theorem measured_nn (σ τ : State m n) (s : Frame n d) : 0 ≤ measured σ τ s :=
  mul_nonneg (prod_nonneg fun _ _ => total_nn ..) (bit_nn _)

theorem measured_bound (σ τ : State m n) (s : Frame n d) :
    measured σ τ s ≤ volumeLimit^Fintype.card (Site n) := by
  rw [measured,← card_univ,← prod_const]
  exact (mul_le_of_le_one_right (prod_nonneg fun _ _ => total_nn ..) (bit_le _)).trans
    (prod_le_prod₀ (fun _ _ => total_nn ..) fun _ _ => total_bound ..)

end QXY.Mark
