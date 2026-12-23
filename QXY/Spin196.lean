module

public import QXY.ThresholdMeter
public import QXY.FrameLimit
public import QXY.SparseCost
public import QXY.Transition
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Low-temperature algebraic half-line for every fixed spin at least 196, without assuming monotonicity. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Weave

open QXY.Ray QXY.Rough QXY.Mark QXY.Polar QXY.Cascade QXY.Mosaic

open QXY.Pulse Filter Topology

variable {m n : ℕ} {J β c : ℝ}

theorem duration_short (hm : Size m) : duration m ≤ 1/1000 := by
  rw [duration,div_le_iff₀ (pow_pos (cap_pos m) _)]
  nlinarith [hm.lower]

theorem licensed_loss (hm : Size m) (hc : 0 ≤ c) (ht : 13 ≤ duration m + c) :
    LicensedLoss (exterior m n hc) := by
  intro S hs hv
  rw [joint_test (duration_pos _).le hc,amount_eq (duration_pos m).le hc]
  have hn : Polar.Normal m n (duration m+c) := fun _ => threshold_meter hm.lower ht
  have hd : 999*duration m ≤ c := by linarith [duration_short hm]
  exact lt_of_le_of_lt (sparse_cost hm hd hn hs) (mul_lt_mul_of_pos_right
    (pow_lt_pow_left₀ (by norm_num [ceiling,testRate]) (by norm_num [ceiling])
      (card_pos.mpr hv).ne') (part_pos ..))

theorem cofinal_winding (hm : Size m) (h : 13 ≤ β*J) (N : ℕ) :
    ∃ n ≥ N, Mosaic.value/4 ≤ U m n J β false := by
  let n := N+N
  have he : Even (side n) := ⟨N+2,by unfold side n; omega⟩
  obtain ⟨P,hP,hh⟩ := Mosaic.success_exists (cost := testRate) he (by norm_num [testRate]) le_rfl
  let a := duration m
  let c := β*J - a
  have ha : 0 ≤ a := (duration_pos ..).le
  have hc : 0 ≤ c := sub_nonneg.mpr (by unfold a; linarith [duration_short hm])
  have hf : a+c = β*J := add_sub_cancel ..
  have hp := licensed_loss (n := n) hm hc (by rwa [hf])
  have hz : amount a (exterior m n hc) = Z m n J β := by
    rw [amount_eq ha hc,hf,Z,heat_eq]; rfl
  have hZ : 0 < Z m n J β := by
    rw [← hz,amount_eq ha hc]; exact part_pos ..
  have hw := exact_wind (exterior m n hc) hm hP hh (hZ.trans_eq hz.symm) hp
  have hu := wind_le_U ha hc hf m n
  refine ⟨n,Nat.le_add_right ..,le_of_mul_le_mul_right ?_ hZ⟩
  change Mosaic.value * amount a _ ≤ 4 * Ray.observe a _ _ at hw
  rw [hz] at hw
  linarith

theorem cold_mass (hm : Size m) (hJ : 0 < J) (h : 13 ≤ β*J) (i : Bool) :
    QXY.mass m J β i = 0 := by
  have hβ : 0 < β := pos_of_mul_pos_left (lt_of_lt_of_le (by norm_num) h) hJ.le
  rw [mass_axis m J β i false]
  by_contra hn
  have hv := massive_vanish hJ hβ ((mass_nonneg hJ hβ m false).lt_of_ne (Ne.symm hn))
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hv.eventually_lt_const
    (div_pos (show 0 < Mosaic.value from Real.exp_pos _) (by norm_num : (0:ℝ)<4)))
  obtain ⟨n,hn,hi⟩ := cofinal_winding hm h N
  exact (hN n hn).not_ge hi

theorem cold_critical (hm : Size m) (hJ : 0 < J) (h : 13 ≤ β*J) (i : Bool) :
    criticalPhase m J β i :=
  criticalPhase_of_zero hJ (pos_of_mul_pos_left (lt_of_lt_of_le (by norm_num) h) hJ.le)
    (cold_mass hm hJ h i)

theorem transition_of_size (hm : Size m) (hJ : 0 < J) : transition m J :=
  of_cold_ray hJ (b := 13/J) fun _ h =>
    cold_critical hm hJ ((div_le_iff₀ hJ).mp h)

end QXY.Weave
