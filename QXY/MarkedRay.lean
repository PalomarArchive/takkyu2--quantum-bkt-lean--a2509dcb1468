module

public import QXY.Settle
public import QXY.Transition
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A cold ray for every fixed spin of at least 500. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Mark

open QXY.Ray QXY.Rough QXY.Pulse Filter Topology


variable {m n : ℕ} {J β : ℝ}

theorem cofinal_winding (hm : Polar.Tall m) (h : Cooling m (β*J)) (N : ℕ) :
    ∃ n ≥ N, payoff/4 ≤ U m n J β false := by
  obtain ⟨n,hn,he,_,_,_⟩ := cofinal_goal N
  obtain ⟨P,hP,hh⟩ := Cluster.prize_exists (a := smallRate) he (by norm_num [smallRate]) le_rfl
  let a := span m
  let c := β*J - a
  have ha : 0 ≤ a := (span_pos ..).le
  have hc : 0 ≤ c := sub_nonneg.mpr (by unfold a; linarith [span_short hm,h.1])
  have hf : a+c = β*J := add_sub_cancel ..
  have hp := licensed_loss (n := n) hm hc (by rwa [hf])
  have hz : amount a (exterior m n hc) = Z m n J β := by
    rw [amount_eq ha hc,hf,Z,heat_eq]; rfl
  have hZ : 0 < Z m n J β := by
    rw [← hz,amount_eq ha hc]; exact part_pos ..
  have hw := exact_wind (exterior m n hc) hm hP hh (hZ.trans_eq hz.symm)
    hp
  have hu := wind_le_U ha hc hf m n
  refine ⟨n,hn,le_of_mul_le_mul_right ?_ hZ⟩
  change payoff * amount a _ ≤ 4 * Ray.observe a _ _ at hw
  rw [hz] at hw
  linarith

theorem cold_mass (hm : Polar.Tall m) (hJ : 0 < J) (h : Cooling m (β*J)) (i : Bool) :
    QXY.mass m J β i = 0 := by
  have hβ : 0 < β := pos_of_mul_pos_left (zero_lt_one.trans_le h.1) hJ.le
  rw [mass_axis m J β i false]
  by_contra hn
  have hv := massive_vanish hJ hβ ((mass_nonneg hJ hβ m false).lt_of_ne (Ne.symm hn))
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hv.eventually_lt_const
    (div_pos payoff_pos (by norm_num : (0:ℝ)<4)))
  obtain ⟨n,hn,hi⟩ := cofinal_winding hm h N
  exact (hN n hn).not_ge hi

theorem cold_critical (hm : Polar.Tall m) (hJ : 0 < J) (h : Cooling m (β*J)) (i : Bool) :
    criticalPhase m J β i :=
  criticalPhase_of_zero hJ (pos_of_mul_pos_left (zero_lt_one.trans_le h.1) hJ.le) (cold_mass hm hJ h i)

theorem transition_of_size (hm : Polar.Tall m) (hJ : 0 < J) : transition m J :=
  of_cold_ray hJ (b := (8/5)/J) fun _ h =>
    cold_critical hm hJ ⟨le_trans (by norm_num) ((div_le_iff₀ hJ).mp h),Or.inr ((div_le_iff₀ hJ).mp h)⟩

end QXY.Mark
