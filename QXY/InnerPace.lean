module

public import QXY.OuterAverage
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Choose rational amplitudes while traversing the inner half of a repair annulus. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Rings

open QXY.Ray

variable {m h r n : ℕ} {x y u v : Plane} {z a b : ℝ}
variable {f g : Plane → ℝ} {L w : ℝ}
variable {y' u' : ℝ}

def innerScale (r m : ℕ) := 9/8 * ((m:ℝ)-r)/(m+r+1:ℝ)

theorem inner_pos (hm : r < m) : 0 < innerScale r m := by
  have hp : 0 < (m:ℝ)-r := sub_pos.mpr (Nat.cast_lt.mpr hm)
  unfold innerScale
  positivity

theorem inner_small (hh : m ≤ 2*r) : innerScale r m < 2/5 := by
  have ht : (m:ℝ) ≤ 2*r := by exact_mod_cast hh
  rw [innerScale,div_lt_iff₀ (by positivity)]
  linarith [Nat.cast_nonneg (α:=ℝ) r]

theorem inner_rise (hm : r < m) (hh : m ≤ 2*r) :
    innerScale r m < innerScale r (m-1) +
      share m*(1-(innerScale r (m-1))^2) := by
  have ha : 0 ≤ (m:ℝ)-r-1 := sub_nonneg.mpr (le_sub_iff_add_le.mpr (by
    exact_mod_cast (show 1+r ≤ m by omega)))
  have hb : 0 ≤ 2*(r:ℝ)-m := sub_nonneg.mpr (by exact_mod_cast hh)
  set a := (m:ℝ)-r-1
  set b := 2*(r:ℝ)-m
  unfold innerScale share
  rw [Nat.cast_sub (by omega : 1 ≤ m),Nat.cast_one,
    show (m:ℝ) = 2*a+b+2 by unfold a b; ring,
    show (r:ℝ) = a+b+1 by unfold a b; ring,
    show 2*a+b+2-1=2*a+b+1 by ring]
  field_simp
  apply sub_pos.mp
  ring_nf
  positivity

structure InnerStep (m : ℕ) (z y : ℝ) : Prop where
  start : 0 ≤ z
  rise : z < y
  small : y^2 < 2/5
  bound : y^2-z^2 ≤ share m*(1-(z^2)^2)
  rat : Ratio y

theorem share_le (hm : 6 ≤ m) : share m ≤ 1 := by
  have ht : (6:ℝ) ≤ m := by exact_mod_cast hm
  rw [share,div_le_iff₀ (by linarith)]
  linarith

theorem inner_next (hr : 5 ≤ r) (hm : r < m) (hh : m ≤ 2*r)
    (hz : 0 ≤ z) (hs : z^2 < 2/5) (ha : innerScale r (m-1) ≤ z^2) :
    ∃ y, InnerStep m z y ∧ innerScale r m ≤ y^2 := by
  have hp : 0 < share m := by
    have : 0 < m := by omega
    unfold share
    positivity
  have hb : innerScale r m < z^2 + share m*(1-(z^2)^2) := by
    have ht : share m*(z^2+innerScale r (m-1)) ≤ 1 := by
      exact (mul_le_mul_of_nonneg_left (show z^2+innerScale r (m-1) ≤ 1 by linarith)
        hp.le).trans (by simpa using share_le (by omega : 6 ≤ m))
    refine (inner_rise hm hh).trans_le ?_
    linarith only [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr ht)]
  have he : z^2 < z^2 + share m*(1-(z^2)^2) :=
    lt_add_of_pos_right _ (mul_pos hp (by nlinarith [sq_nonneg z]))
  let lo := max (innerScale r m) (z^2)
  let hi := min (2/5) (z^2+share m*(1-(z^2)^2))
  have hl : 0 ≤ lo := le_max_of_le_right (sq_nonneg _)
  have hu : lo < hi := max_lt (lt_min (inner_small hh) hb) (lt_min hs he)
  obtain ⟨q,hq,hq'⟩ := exists_rat_btwn (Real.sqrt_lt_sqrt hl hu)
  have hq₁ := (Real.sqrt_lt hl (lt_of_le_of_lt (Real.sqrt_nonneg _) hq).le).mp hq
  have hq₂ := (Real.lt_sqrt (lt_of_le_of_lt (Real.sqrt_nonneg _) hq).le).mp hq'
  have ht := lt_min_iff.mp hq₂
  have hd := max_lt_iff.mp hq₁
  exact ⟨q,⟨hz,by nlinarith [hd.2,lt_of_le_of_lt (Real.sqrt_nonneg _) hq],ht.1,by linarith only [ht.2],
    ⟨q,rfl⟩⟩,hd.1.le⟩

end QXY.Rings
