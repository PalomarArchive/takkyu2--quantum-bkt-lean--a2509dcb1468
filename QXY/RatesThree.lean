module

public import QXY.ReadRate
public import QXY.TwoWidths
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Certified parameters of the short interval at rate three. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Pulse

open QXY.Rough

theorem inside_valid {l : List Node} {b : ℕ} (hb : b ≤ 2000000000) (h : inside l b = true) :
    valid l = true := by
  rw [valid_iff]
  simp only [inside,List.all_eq_true,decide_eq_true_eq] at h
  exact fun x hx => ⟨(h x hx).1,(h x hx).2.1.trans (Nat.mul_le_mul_left _ hb)⟩

theorem correct : table.Correct := by
  refine ⟨by decide,?_,?_,by decide,by decide,by decide,by decide,by decide,
    inside_valid (by decide : 1300 ≤ 2000000000) wide_range,
    inside_valid (by decide : 100000 ≤ 2000000000) slim_range,
    fun j hj => table.read (checked hj)⟩
  · change 0 < ((3:ℕ):ℝ)/((1:ℕ):ℝ)
    norm_num
  change ((3:ℕ):ℝ)/((1:ℕ):ℝ) ≤ 5
  norm_num

theorem table_rate : table.rate = 3 := by
  change ((3:ℕ):ℝ)/((1:ℕ):ℝ) = 3
  norm_num

end QXY.Pulse
