module

public import QXY.Permission
public import QXY.SpotSize
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Nonnegative good and bad site weights on every finite clock grid. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Mark

open QXY.Ray QXY.Rough QXY.Polar
variable {m n d : ℕ} {σ τ : State m n} {x : Site n}

variable {s t : Frame n d}

variable (σ τ x s)

def base := bit (InsideMeter σ τ x) * (rowAt σ τ x).note (phase σ τ x) (chosen x s)
def ready := base σ τ x s * quota σ τ x s
def spoil := max 0 (raw σ τ x (spot x s) (chosen x s) - ready σ τ x s)
def total := spoil σ τ x s + ready σ τ x s

theorem base_nn : 0 ≤ base σ τ x s := mul_nonneg (bit_nn _) (Exposure.note_nn ..)
theorem ready_nn : 0 ≤ ready σ τ x s := mul_nonneg (base_nn ..) (quota_nn ..)
theorem spoil_nn : 0 ≤ spoil σ τ x s := le_max_left ..
theorem total_nn : 0 ≤ total σ τ x s := add_nonneg (spoil_nn ..) (ready_nn ..)

def volumeLimit : ℝ := 1+(3/2:ℝ)^800

theorem limit_nn : 0 ≤ volumeLimit := by unfold volumeLimit; positivity

theorem total_max :
    total σ τ x s = max (ready σ τ x s) (raw σ τ x (spot x s) (chosen x s)) := by
  rw [total,spoil,← max_add_add_right,zero_add,sub_add_cancel]

set_option exponentiation.threshold 400 in
theorem total_bound : total σ τ x s ≤ volumeLimit := by
  rw [total_max]
  refine max_le ?_ (raw_le ..)
  refine (mul_le_of_le_one_right (base_nn ..) (quota_le ..)).trans ?_
  refine (mul_le_of_le_one_left (Exposure.note_nn ..) (bit_le _)).trans ?_
  refine (Exposure.note_bound ..).trans (le_trans ?_ (le_add_of_nonneg_left zero_le_one))
  exact le_trans (by norm_num : (2:ℝ)^160 ≤ (3/2:ℝ)^322)
    (pow_le_pow_right₀ (by norm_num) (by decide))

theorem typical_failure (hm : Tall m) (h : regular σ τ x s)
    (hv : gap σ τ x (countNear x s) < 1) :
    spoil σ τ x s ≤ gap σ τ x (countNear x s) * total σ τ x s := by
  have hd : lossAt σ τ x (spot x s).card ≤ lossAt σ τ x (countNear x s) :=
    lossAt_mono (spot_upper ..)
  have hn : 0 ≤ lossAt σ τ x (countNear x s) := lossAt_nn ..
  unfold gap at hv ⊢
  have he := raw_small (chosen x s) h.1 hm hd (by linarith [budget_pos])
  have ht := mul_le_mul_of_nonneg_left he (show 0 ≤ 1-budget/2 by linarith [budget_le])
  have hu := mul_le_mul_of_nonneg_right (easy_quota h.2.1 h.2.2) ((rowAt σ τ x).note_nn (phase σ τ x) (chosen x s))
  have hg := show 0 ≤ budget/2+2*lossAt σ τ x (countNear x s) by linarith [budget_pos]
  have hh := le_max_right (ready σ τ x s) (raw σ τ x (spot x s) (chosen x s))
  rw [← total_max] at hh
  rw [spoil]
  refine max_le (mul_nonneg hg (total_nn ..)) (le_trans ?_ (mul_le_mul_of_nonneg_left hh hg))
  rw [ready,base,bit_true h.1,one_mul]
  have hx := mul_nonneg hn (raw_nn σ τ x (spot x s) (chosen x s))
  linarith only [hx,mul_nonneg budget_pos.le hx,hu,ht]

theorem local_failure (hm : Tall m) :
    spoil σ τ x s ≤ (lapse m n).value σ τ (book s) x * total σ τ x s := by
  have hh : spoil σ τ x s ≤ total σ τ x s := le_add_of_nonneg_right (ready_nn ..)
  change _ ≤ (if ValidWord σ τ x (book s) then min 1 (gap σ τ x _) else 1) * _
  rw [localCount_eq,← regular_iff]
  split
  next h =>
    rcases lt_or_ge (gap σ τ x (countNear x s)) 1 with ht|ht
    · rw [min_eq_right ht.le]; exact typical_failure σ τ x s hm h ht
    rw [min_eq_left ht,one_mul]
    exact hh
  rwa [one_mul]

end QXY.Mark
