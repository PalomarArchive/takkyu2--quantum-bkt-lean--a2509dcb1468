module

public import QXY.PolarRatio
public import QXY.Massless
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A positive-temperature half-line for a single fixed Hamiltonian, for every sufficiently large spin. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Ray

open Filter Topology

variable {p : Settings} {J β : ℝ} {m : ℕ}

theorem sample_even (k : ℕ) : Even (side (sample k)) := by
  rw [sample_size]
  exact Even.pow_of_ne_zero (by decide : Even 2) (by omega)

theorem sample_ge (k : ℕ) : k ≤ sample k := by
  have h := Nat.lt_two_pow_self (n := 30+13*k)
  unfold sample
  omega

theorem cold_sample (hl : Large p m) (h : coldCut p m ≤ β*J) (k : ℕ) :
    1/4 ≤ U m (sample k) J β false := by
  let a := sliceTime p m
  let c := β*J - a
  have ha : 0 ≤ a := (slice_pos ..).le
  have ht : 2*a ≤ β*J := enough_time h
  have hc : 0 ≤ c := by unfold c; linarith
  have he : a+c = β*J := add_sub_cancel ..
  have hh : coldCut p m ≤ a+c := h.trans_eq he.symm
  have hp := extreme_tail (sample_even k) hl ha hc (all_polar hl hh (sample k))
  have hz : amount a (exterior m (sample k) hc) = Z m (sample k) J β := by
    rw [amount_eq ha hc,he,Z,heat_eq]; rfl
  have hZ : 0 < Z m (sample k) J β := by
    rw [← hz,amount_eq ha hc]; exact part_pos ..
  have hw := exact_wind p (exterior m (sample k) hc) hl (hZ.trans_eq hz.symm)
    hp (burst_tail p hc m (sample k))
  have hu := wind_le_U ha hc he m (sample k)
  apply le_of_mul_le_mul_right _ hZ
  rw [hz] at hw
  linarith

theorem cold_mass (hJ : 0 < J) (hβ : 0 < β) (hl : Large p m)
    (h : coldCut p m ≤ β*J) (i : Bool) : mass m J β i = 0 := by
  rw [mass_axis m J β i false]
  by_contra hn
  have hv := massive_vanish hJ hβ ((mass_nonneg hJ hβ m false).lt_of_ne (Ne.symm hn))
  obtain ⟨k,hk⟩ := eventually_atTop.mp (hv.eventually_lt_const (by norm_num : (0:ℝ)<1/4))
  exact (hk (sample k) (sample_ge k)).not_ge (cold_sample hl h k)

theorem cold_ray (hl : Large p m) (hJ : 0 < J) :
    ∃ b : ℝ, 0 < b ∧ ∀ β ≥ b, ∀ i, mass m J β i = 0 ∧ algebraic m J β i := by
  have hp : 0 < coldCut p m / J := div_pos (cold_pos_time (p := p) (m := m) le_rfl) hJ
  refine ⟨_,hp,fun β hβ i => ?_⟩
  have hh := hp.trans_le hβ
  have he := cold_mass hJ hh hl ((div_le_iff₀ hJ).mp hβ) i
  exact ⟨he,massless hJ hh he⟩

theorem large_spin :
    ∃ M : ℕ, ∀ m ≥ M, ∀ J : ℝ, 0 < J →
      ∃ b : ℝ, 0 < b ∧ ∀ β ≥ b, ∀ i, mass m J β i = 0 ∧ algebraic m J β i := by
  obtain ⟨p⟩ := settings_exist
  obtain ⟨M,hM⟩ := large_eventual p
  exact ⟨M,fun m hm _ hJ => cold_ray (hM m hm) hJ⟩

end QXY.Ray
