module

public import QXY.OfferBound
public import QXY.CoverPrize
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The current-independent revenue factor per clean bond cancels in conditional winding estimates. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Mark

open QXY.Ray QXY.Pulse

variable {n : ℕ} {P : Finset (Site n) → ℝ}

def safety (B : Finset (Site n)) := ∏ e : Bond n, if Clear B e then cushion else 1

theorem safety_pos (B : Finset (Site n)) : 0 < safety B := prod_pos fun _ _ => by
  split
  · exact cushion_pos
  exact zero_lt_one

theorem target_stream (B : Finset (Site n)) (D : Site n → ℝ) (z : Current n) :
    streamWeight B D (fun _ => targetMass) z =
      safety B * streamWeight B D (fun _ => approx) z := by
  rw [streamWeight,streamWeight,← mul_assoc,safety,← prod_mul_distrib]
  congr 1
  refine prod_congr rfl fun e _ => ?_
  by_cases he : Clear B e
  · simp [he,targetMass]
  simp [he]

theorem original_cost (h : Weight targetMass) : Weight approx := by
  refine ⟨approx_nn,(h.sum.mul_left cushion⁻¹).congr (fun j => ?_)⟩
  exact inv_mul_cancel_left₀ cushion_pos.ne' _

theorem target_reward (hh : Polar.Prize P) (B : Finset (Site n)) (D : Site n → ℝ) (b : ℝ)
    (h : Weight targetMass) :
    Reward (P B) (beyond n b) (streamWeight B D (fun _ => targetMass)) := by
  rw [show streamWeight B D (fun _ => targetMass) =
        fun z => safety B * streamWeight B D (fun _ => approx) z from funext (target_stream B D)]
  exact reward_scale (safety_pos B).le (hh B D b (original_cost h))

end QXY.Mark
