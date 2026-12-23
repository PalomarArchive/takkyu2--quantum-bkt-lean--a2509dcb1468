module

public import QXY.Mass
import Mathlib.Tactic.FunProp

/-! Openness in inverse temperature, with the spin and Hamiltonian held fixed. -/

@[expose] public section
noncomputable section

open Classical Filter Topology NormedSpace Matrix
open scoped Matrix.Norms.Operator

namespace QXY

variable {m n : ℕ} {J β : ℝ} {i : Bool}

theorem twisted_cont_beta (m n : ℕ) (J : ℝ) (i : Bool) (θ : ℝ) :
    Continuous (fun β => twistedZ m n J β i θ) := by
  have h : Continuous (fun β : ℝ => (-(β:ℂ)) • twistedH m n J i θ) := by fun_prop
  have he := (exp_continuous.comp h)
  exact Complex.continuous_re.comp ((traceLinearMap (State m n) ℂ ℂ).continuous_of_finiteDimensional.comp he)

theorem Z_cont_beta (m n : ℕ) (J : ℝ) : Continuous (Z m n J) := by
  simpa only [zero_angle] using twisted_cont_beta m n J false 0

theorem D_cont_beta (hJ : 0 < J) (hβ : 0 < β) (m n : ℕ) (i : Bool) :
    ContinuousAt (fun t => D m n J t i) β :=
  continuousAt_const.sub ((twisted_cont_beta m n J i (Real.pi/2)).continuousAt.div
    (Z_cont_beta m n J).continuousAt (Z_pos hJ.le hβ.le m n).ne')

theorem mass_open (hJ : 0 < J) (m : ℕ) (i : Bool) :
    IsOpen {β | 0 < β ∧ 0 < mass m J β i} := by
  rw [isOpen_iff_mem_nhds]
  rintro β ⟨hβ,h⟩
  obtain ⟨k,hk⟩ := (mass_pos_iff hJ hβ).mp h
  filter_upwards [lt_mem_nhds hβ, (D_cont_beta hJ hβ m (2*k) i).eventually
    (gt_mem_nhds hk)] with t ht he
  exact ⟨ht,(mass_pos_iff hJ ht).mpr ⟨k,he⟩⟩

end QXY
