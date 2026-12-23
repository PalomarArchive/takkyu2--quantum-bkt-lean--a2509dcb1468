module

public import QXY.Residual
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Apply the release estimate conditionally, allowing an arbitrary winding offset. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Ray

variable {n m d k : ℕ} (p : Settings) (σ τ : State m n) (B : Finset (Site n))

def winds (b : ℝ) (u : List (Arc n)) := (wind false u : ℝ) + b ≠ 0

def moved (b : ℝ) (y : Script n d × Current n) :=
  flux n (realFlow y.2) + ((wind false (reading y.1):ℝ) + b) ≠ 0

theorem moved_eq (s : Script n d) (b : ℝ) : moved b (strip B s,free B s) ↔ winds b (reading s) := by
  rw [moved,winds,wind_net B s,add_assoc]

theorem dressed_wind (hh : huge n k) (b : ℝ) (s : Script n d) :
    success k B * (∑' z, dressed p σ τ B (s,z)) ≤
      2 * ∑' z, dressed p σ τ B (s,z) * bit (moved b (s,z)) := by
  have he := channel_winding (profiles p σ B) hh
    ((wind false (reading s):ℝ) + b) (demand σ τ s)
  simp only [dressed,moved,mul_assoc,tsum_mul_left]
  rw [mul_left_comm (success k B),mul_left_comm (2:ℝ)]
  rw [mul_left_comm (success k B),mul_left_comm (2:ℝ)]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left he (paint_nn p σ τ B s)) (remaining_nn p B s)

theorem show_wind (hh : huge n k) (b : ℝ) (d : ℕ) :
    success k B * (∑' s : Script n d, showing p σ τ B s) ≤
      2 * ∑' s : Script n d, showing p σ τ B s * bit (winds b (reading s)) := by
  have h := paint_push p σ τ B d
  have hw := show_weight p σ τ B d
  have hd := h.weight hw
  have ht := (hd.mask (moved b)).sum
  have he : (∑' s : Script n d, showing p σ τ B s * bit (winds b (reading s))) =
      ∑' y : Script n d × Current n, dressed p σ τ B y * bit (moved b y) := by
    simpa only [moved_eq] using h.integrate (g := fun y => bit (moved b y))
      (hw.mask (fun s => moved b (strip B s,free B s))).sum
  rw [he,← (shift_series hw.sum.hasSum h).tsum_eq,hd.sum.tsum_prod,ht.tsum_prod,
    ← tsum_mul_left,← tsum_mul_left]
  exact (hd.sum.prod.mul_left _).tsum_le_tsum (dressed_wind p σ τ B hh b) (ht.prod.mul_left _)

end QXY.Ray
