module

public import QXY.GreenResidual
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Clip an explicit subsolution at zero at both boundaries. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Rings

open QXY.Ray

variable {m h r n : ℕ} {x y : Plane} {z a b L : ℝ} {i j : ℕ} {v : ℕ → ℝ}

def wedge (r h m : ℕ) := max 0 (dip r h m)

theorem Ratio.pow (ha : Ratio a) (m : ℕ) : Ratio (a^m) := by
  obtain ⟨x,rfl⟩ := ha
  exact ⟨x^m,by simp⟩

theorem wedge_profile (hr : 1 ≤ r) (hh : r < h) :
    Profile r h (wedge r h) where
  valid := hr
  room := hh
  simple m := by
    rw [wedge,max_def]
    split
    · exact (show Ratio (15/38) from ⟨15/38,by norm_num⟩).mul
        (((ration_one.div ((ration_nat m).pow _)).sub (ration_one.div ((ration_nat h).pow _))).sub
          (((ration_nat r).pow _).mul (ration_one.div ((ration_nat m).pow _))))
    exact ration_zero
  inner m hm := by
    have hx : 1/(m:ℝ)^2 ≤ (r:ℝ)^3*(1/(m:ℝ)^5) := by
      rcases m.eq_zero_or_pos with he|he
      · simp [he]
      field_simp
      exact pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr hm) _
    rw [wedge,max_eq_left]
    unfold dip
    linarith [show (0:ℝ) ≤ 1/(h:ℝ)^2 by positivity]
  outer m hm := by
    have hx : 1/(m:ℝ)^2 ≤ 1/(h:ℝ)^2 :=
      one_div_le_one_div_of_le (pow_pos (Nat.cast_pos.mpr (Nat.zero_lt_of_lt hh)) 2)
        (pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr hm) _)
    rw [wedge,max_eq_left]
    unfold dip
    linarith [show (0:ℝ) ≤ (r:ℝ)^3*(1/(m:ℝ)^5) by positivity]
  nonneg _ := le_max_left ..

theorem wedge_ok (hr : 1 ≤ r) (hh : r < h) :
    Adequate r h (wedge r h) := by
  intro m ha _ hx
  have hm : r < m := ha.lt_of_ne fun he =>
    (ne_of_gt hx) ((wedge_profile hr hh).inner m he.ge)
  have hu : 2 ≤ (m:ℝ) := by exact_mod_cast (show 2 ≤ m by omega)
  have hv := dip_adequate hu r h (by positivity)
  have hl : dip r h (m-1:ℝ) ≤ wedge r h (m-1) := by
    rw [wedge,Nat.cast_sub (by omega),Nat.cast_one]
    exact le_max_right ..
  have hd : dip r h (m+1:ℝ) ≤ wedge r h (m+1) := by
    rw [wedge,Nat.cast_add_one]
    exact le_max_right ..
  have he : wedge r h m = dip r h m :=
    max_eq_right (lt_of_not_ge (by intro h; exact hx.ne' (max_eq_left h))).le
  rw [he]
  exact (diffOp_drop hu hl hd).trans hv

end QXY.Rings
