module

public import QXY.FilmCover
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Compare each nonnegative integral current to both its lower and upper allowances. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Mosaic

open QXY.Ray QXY.Pulse Real

variable {a b c d k l n i j r s : ℕ} {x y z t h u v q : ℝ}

open Window

def sectionBox (k : ℕ) := addBoxes (fun o => o.lightBox (16*k)) painting

theorem section_ok (k : ℕ) : (sectionBox k).Holds (basis k) := by
  have h := collect_holds (G:=fun o => o.lightBox (16*k))
    (f:=fun o => o.light (↑(16*k:ℕ)/16)) painting (fun o => o.lightBox_holds _)
  rw [show (↑(16*k:ℕ):ℝ)/16 = ↑(k:ℤ) by push_cast; ring] at h
  exact h

def lowerCheck (k : ℕ) : Bool :=
  decide (((portionBox k).times (highBox k)).hi ≤ (sectionBox k).lo)
def upperCheck (k : ℕ) : Bool :=
  decide ((sectionBox k).hi ≤ ((shave k).times (lowBox k (cut k))).lo)

set_option maxRecDepth 8000
set_option maxHeartbeats 20000000

theorem lower_grid : Cascade.scan lowerCheck 26 = true := by decide +kernel
theorem upper_grid : Cascade.scan upperCheck 67 = true := by decide +kernel

theorem earned (k : ℕ) {w : ℝ} (hp : HasSum (fun i => weighted (k+i)*weighted i) w) :
    portion k*w ≤ basis k := by
  rcases lt_or_ge k 26 with hk|hk
  · exact (mul_le_mul_of_nonneg_left (income_le hp) (portion_nn _)).trans
      (((portion_ok k).times (high_ok k)).cmp (section_ok k)
        (of_decide_eq_true (Cascade.scan_spec lower_grid hk)))
  rw [empty_portion hk,zero_mul]
  exact (basis_pos _).le

theorem capped (hk : k ≤ 66) : basis k ≤ portionCap k * catalog.prefixSum k (cut k) :=
  (section_ok k).cmp ((shave_ok k).times (low_ok k (cut k)))
    (of_decide_eq_true (Cascade.scan_spec upper_grid (Nat.lt_succ_of_le hk)))

end QXY.Mosaic
