module

public import QXY.BoseHermitian
public import QXY.RealSectors
public import QXY.DominateAngle
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Absolute summation over the canonical twisted traces, with no real-part projection needed. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Bose

open Matrix NormedSpace Filter Topology

variable {n m k ν : ℕ} {β : ℝ}

def angleAt (n ν : ℕ) (β : ℝ) (i : Bool) (θ : ℝ) (m : ℕ) (σ : State m n) :=
  (exp ((-(β:ℂ)) • threaded m n ν i θ) σ σ).re

theorem angle_stable (n ν : ℕ) (β : ℝ) (i : Bool) (θ : ℝ) :
    Stabilizes (angleAt n ν β i θ) (fun k => (sectorAngle n k ν β i θ).re) := by
  intro k m h
  rw [level,← inBox_sum h]
  simp only [sectorAngle,Matrix.trace,Complex.re_sum,diag_apply]
  exact sum_congr rfl fun σ _ => congrArg Complex.re (angled_heat_restricts h n ν β i θ σ σ)

theorem angle_dominated (m n k ν : ℕ) (hb : 0 < β) (i : Bool) (θ : ℝ) :
    ‖level (angleAt n ν β i θ m) k‖ ≤ (sectorHeat n k ν β).trace := by
  refine le_trans ?_ ((mass_growing n ν hb.le).dominate (mass_stable n ν β) m k)
  unfold level
  refine (norm_sum_le _ _).trans (sum_le_sum fun σ _ => ?_)
  rw [Real.norm_eq_abs]
  exact (Complex.abs_re_le_norm _).trans (heat_diamagnetic m ν hb.le i θ σ σ)

theorem angle_fock_real (n ν : ℕ) (hb : 0 < β) (i : Bool) (θ : ℝ) :
    HasSum (fun k => (sectorAngle n k ν β i θ).re) (angled n ν β i θ) := by
  refine dominated_sector (angle_stable n ν β i θ) ?_ (grand_fock n ν hb).summable
    (fun m k => angle_dominated m n k ν hb i θ)
  simpa only [angleAt,angle,Matrix.trace,Complex.re_sum,diag_apply] using angle_limit n ν hb i θ

theorem angle_fock (n ν : ℕ) (hb : 0 < β) (i : Bool) (θ : ℝ) :
    HasSum (fun k => (exp ((-(β:ℂ)) • sectorTwist n k ν i θ)).trace)
      (angled n ν β i θ : ℂ) := by
  refine ((angle_fock_real n ν hb i θ).map Complex.ofRealHom
    Complex.continuous_ofReal).congr_fun fun k => ?_
  exact Complex.ext rfl (sector_angle_pos n k ν β i θ).2

theorem angle_full_pos (n ν : ℕ) (hb : 0 < β) (i : Bool) (θ : ℝ) :
    0 < angled n ν β i θ := by
  have hs := angle_fock_real n ν hb i θ
  exact (sector_angle_pos n 0 ν β i θ).1.trans_le ((hs.summable.le_tsum 0
    (fun k _ => (sector_angle_pos n k ν β i θ).1.le)).trans_eq hs.tsum_eq)

theorem angle_full_le (n ν : ℕ) (hb : 0 < β) (i : Bool) (θ : ℝ) :
    angled n ν β i θ ≤ grand n ν β := by
  refine hasSum_le (fun k => ?_) (angle_fock_real n ν hb i θ) (grand_fock n ν hb)
  have hd := angle_dominated k n k ν hb i θ
  rw [angle_stable n ν β i θ (le_refl k),Real.norm_eq_abs] at hd
  exact (le_abs_self _).trans hd

end QXY.Bose
