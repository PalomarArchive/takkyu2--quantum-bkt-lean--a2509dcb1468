module

public import QXY.GreenSlope
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Control the innermost rings exactly, including the three-square probe. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Rings

open QXY.Ray

variable {m h r n : ℕ} {x y : Plane} {z a b L : ℝ} {i j : ℕ} {v : ℕ → ℝ}

theorem wedge_smooth (hr : 1 ≤ r) (h : ℕ) :
    Smooth r h (wedge r h) (13/5/(r:ℝ)) := by
  intro m hm _
  have ht : (r:ℝ) ≤ m := Nat.cast_le.mpr hm
  have hv : (1:ℝ) ≤ r := by exact_mod_cast hr
  refine (wedge_charge hr hm h).trans ((fee_le (hv.trans ht) ht (by positivity)).trans ?_)
  exact div_le_div_of_nonneg_left (by norm_num) (by linarith) ht

theorem five_smooth (h : ℕ) :
    Smooth 5 h (wedge 5 h) (303/1000) := by
  intro m hm hh
  refine (wedge_charge (by decide) hm h).trans ?_
  rcases lt_or_ge m 9 with he|he
  · interval_cases m <;> norm_num [fee,kernel,spacing,excursion,mean2,max_def,abs_of_neg,abs_of_pos]
  have hv : (9:ℝ) ≤ m := by exact_mod_cast he
  refine (fee_le (by linarith) (by push_cast; linarith) (by positivity)).trans ?_
  rw [div_le_iff₀ (by linarith : (0:ℝ) < m)]
  linarith

def bow (m : ℕ) : ℝ := if m = 2 then 1/20 else 0

theorem bow_profile : Profile 1 3 bow where
  valid := le_rfl
  room := by decide
  simple m := by unfold bow; split; exact ⟨1/20,by norm_num⟩; exact ration_zero
  inner m h := ite_eq_right (by omega)
  outer m h := ite_eq_right (by omega)
  nonneg m := by unfold bow; split <;> norm_num

theorem bow_ok : Adequate 1 3 bow := by
  intro m hm he hx
  have hu : m = 2 := by unfold bow at hx; split at hx; assumption; linarith
  subst m
  norm_num [bow,coefR,coefT]

theorem bow_smooth : Smooth 1 3 bow (17/20) := by
  intro m hm hh
  interval_cases m <;> norm_num [charge,spacing,bow,excursion,mean2,max_def]

theorem bow_span : spanSum 1 3 bow = 17/15 := by
  rw [spanSum,sum_Ico_succ_top (by decide : 1 ≤ 2),sum_Ico_succ_top (by decide : 1 ≤ 1)]
  norm_num [credit,spacing,bow]

end QXY.Rings
