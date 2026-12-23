module

public import QXY.Statements
public import QXY.MarkedRay
public import QXY.Spin196
public import QXY.AngleLaw
public import QXY.BoseParticle
public import QXY.BoseTransition
public import QXY.BoseCenter
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The public results. All quantifiers and predicates are expanded in the independent specification. -/

@[expose] public section
noncomputable section

open Classical Filter Topology

namespace QXY

theorem model_faithfulness : ModelFaithfulness := faithful_model

theorem thermal_response : ThermalResponse := by
  intro m n J β hJ hβ i
  have h := (mul_pos hβ hJ).le
  exact ⟨Z_pos hJ.le hβ.le m n,Z_lower hJ.le hβ.le m n,G_pos hJ hβ m,
    fun θ => ⟨twistedH_self ..,twistedZ_complex ..,twistedZ_pos ..,
      angle_le hJ.le hβ.le m n i θ,angle_even ..⟩,zero_angle ..,angle_periodic m n J β i,
    logTwist_diff h m n i,logTwist_stationary h m n i,logTwist_curvature h m n i,
    D_pos hJ hβ m n i,(D_range hJ.le hβ.le m n i).2,D_le_U hJ.le hβ.le m n i⟩

theorem mass_criterion : MassCriterion :=
  ⟨alpha_spec,fun _ h => threshold_unique h alpha_spec,fun m J β hJ hβ i =>
    ⟨mass_nonneg hJ hβ m i,mass_axis m J β i,bounded_rates hJ hβ m i,
    fun _ => lt_mass_iff hJ hβ,mass_zero_iff hJ hβ,mass_open hJ m i,exact_rates hJ hβ m i⟩⟩

theorem all_spin_dichotomy : AllSpinDichotomy := by
  intro m J β hJ hβ i
  have hv : massivePhase m J β i ↔ Tendsto (fun n => U m n J β i) atTop (𝓝 0) := by
    refine ⟨fun h => h.2.2, fun h => ?_⟩
    rcases all_spin hJ hβ m i with ha|ha
    · exact ha
    obtain ⟨n,hn⟩ := (h.eventually_lt_const (by norm_num : (0:ℝ) < 2/25)).exists
    exact (hn.not_ge (stiffness hJ hβ ha.1 n i).le).elim
  refine ⟨all_spin hJ hβ m i,phases_disjoint m J β i,
    ⟨fun h => (mass_pos_iff hJ hβ).mp h.1,
      fun h => massivePhase_of_pos hJ hβ ((mass_pos_iff hJ hβ).mpr h)⟩,
    hv,⟨?_,?_⟩,⟨fun h => h.2,fun h => ⟨(massless_iff hJ hβ).mpr h,h⟩⟩,?_⟩
  · intro h
    obtain ⟨r,hr,hr'⟩ := exists_between h.1
    exact ⟨r,hr,h.2.1 r hr hr'⟩
  · rintro ⟨r,hr,he⟩
    exact hv.mpr (vanishing_of_exponential hJ hβ hr he)
  intro hc
  exact ⟨fun k => ((mass_zero_iff hJ hβ).mp hc.1 k).trans (D_le_U hJ.le hβ.le m _ _),
    fun n => stiffness hJ hβ hc.1 n i⟩

theorem power_law : PowerLaw := by
  intro m J β hJ hβ
  refine ⟨fun n x => ?_,no_condensation hJ.le hβ.le m⟩
  have he : exponent m J β / 2 = 1/(128*(1+β*J*(spin m+1/2)^2)) := by
    rw [exponent,cap,div_div]
    ring
  rw [← he]
  exact graph_upper hJ.le hβ.le m x

theorem high_temperature : HotRegion := by
  intro m J β hJ hβ h
  exact ⟨fun i => massivePhase_of_pos hJ hβ (mass_high hJ hβ h i),
    fun n => ⟨high_G hJ.le hβ.le h,high_U hJ.le hβ.le h n⟩⟩

theorem bkt_transition : BKTTransition := by
  obtain ⟨M,hM⟩ := Ray.large_spin
  refine ⟨⟨M,fun J hJ => ?_⟩,fun m hm J hJ => ?_⟩
  · obtain ⟨_,_,hc⟩ := hM M le_rfl J hJ
    exact of_cold_ray hJ hc
  refine ⟨Weave.transition_of_size hm hJ,fun β ht => ?_⟩
  rcases ht with ht|⟨hs,ht⟩|⟨hs,ht⟩
  · exact Weave.cold_critical hm hJ ht
  · exact Mark.cold_critical (by unfold Polar.Tall cap; linarith : Polar.Tall m)
      hJ ⟨by linarith,Or.inr ht⟩
  exact Mark.cold_critical (by unfold Polar.Tall cap; linarith : Polar.Tall m)
    hJ ⟨ht,Or.inl (by unfold cap; linarith)⟩

theorem full_fock : FullFock := by
  refine ⟨fun _ => Bose.number_sector,fun n k => ⟨Bose.sector_nonempty n k,?_⟩,
    fun n ν β hb => ⟨Bose.grand_lb n ν hb,Bose.grand_limit n ν hb,Bose.grand_fock n ν hb,
      fun x => ⟨Bose.green_pos ν hb x,Bose.green_limit ν hb x,Bose.numerator_fock ν hb x⟩,
      fun i θ => ⟨fun k => Bose.sector_self n k ν i θ,Bose.angle_limit n ν hb i θ,
        Bose.angle_fock n ν hb i θ⟩⟩⟩
  intro x y σ τ
  rw [Bose.sectorMove,Matrix.submatrix_apply,Bose.move_entry]
  by_cases h : Bose.stepMove x y σ.val τ.val
  · rw [ite_eq_left h]
    exact (ite_eq_left h).symm
  rw [ite_eq_right h]
  exact (ite_eq_right h).symm

theorem bose_response : BoseResponse := by
  intro n ν β hb i
  exact ⟨fun θ => ⟨Bose.angle_full_pos n ν hb i θ,Bose.angle_full_le n ν hb i θ,
    Bose.angled_even n ν hb i θ⟩,Bose.angled_zero n ν hb i,Bose.angled_periodic n ν hb i,
    Bose.log_full_diff n ν hb i,Bose.log_stationary n ν hb i,Bose.log_full_hessian n ν hb i,
    Bose.modulus_pos n ν hb i,Bose.modulus_limit n ν hb i⟩

theorem bose_power_law : BosePowerLaw := by
  intro ν β hb
  exact ⟨⟨Bose.amplitude ν β,Bose.eta ν β,Bose.amplitude_pos ν hb,Bose.eta_pos ν hb,
    fun _ => Bose.power_upper ν hb⟩,Bose.no_condensation ν hb⟩

theorem bose_bkt : BoseBKT := by
  refine ⟨fun ν β _ => Bose.disjoint_regimes ν β,fun ν β hb he => ?_,
    fun ν hν => ?_⟩
  · have hh := Bose.hot_explicit ν hb he
    exact ⟨Bose.short_of_hot hb hh,fun n => ⟨Bose.hot_G hb hh,Bose.hot_U hb hh n⟩⟩
  have hp := Bose.fixed_stable hν
  exact ⟨fun _ hb => ⟨Bose.algebraic_of_cold hp hb,fun n =>
    ⟨Bose.low_modulus hp hb n,Bose.low_green hp hb⟩⟩,Bose.thermal_edges hp⟩

end QXY
