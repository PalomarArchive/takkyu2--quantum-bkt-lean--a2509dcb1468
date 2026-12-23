module

public import QXY.Dominate
public import QXY.AngleLaw
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Existence of both derivatives after removing the ceiling and the full thermal winding formula. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Bose

open Matrix Filter Topology

variable {n ν : ℕ} {β : ℝ}

def fullSpeed (n ν : ℕ) (β : ℝ) (i : Bool) (θ : ℝ) :=
  ∑' j, inc (fun m => deriv (angle m n ν β i) θ) j

def fullAccel (n ν : ℕ) (β : ℝ) (i : Bool) (θ : ℝ) :=
  ∑' j, inc (fun m => deriv (deriv (angle m n ν β i)) θ) j

theorem angled_deriv (n ν : ℕ) (hb : 0 < β) (i : Bool) (θ : ℝ) :
    HasDerivAt (angled n ν β i) (fullSpeed n ν β i θ) θ := by
  have hh := major_finite n ν hb
  have he : angled n ν β i = fun z => ∑' j, inc (fun m => angle m n ν β i z) j :=
    funext fun z => inc_value ((angle_cost n ν hb.le i z).sum hh)
  rw [he]
  refine inc_deriv (F := fun m => angle m n ν β i) (G := fun m => deriv (angle m n ν β i))
    (fun m y => ?_) hh (deriv_cost n ν hb.le i) ((angle_cost n ν hb.le i 0).sum hh) θ
  exact (seam_first (high_self m ν) hb.le n i y).differentiableAt.hasDerivAt

theorem angled_second (n ν : ℕ) (hb : 0 < β) (i : Bool) (θ : ℝ) :
    HasDerivAt (fullSpeed n ν β i) (fullAccel n ν β i θ) θ := by
  have hh := major_finite n ν hb
  refine inc_deriv (F := fun m => deriv (angle m n ν β i))
    (G := fun m => deriv (deriv (angle m n ν β i))) (fun m y => ?_) hh
      (second_cost n ν hb.le i) ((deriv_cost n ν hb.le i 0).sum hh) θ
  exact (seam_second (high_self m ν) hb.le n i y).differentiableAt.hasDerivAt

theorem angled_zero (n ν : ℕ) (hb : 0 < β) (i : Bool) :
    angled n ν β i 0 = grand n ν β := by
  have hh := angle_limit n ν hb i 0
  simp only [angle_zero _ _ _ hb.le] at hh
  exact tendsto_nhds_unique hh (grand_limit n ν hb)

theorem speed_zero (n ν : ℕ) (hb : 0 < β) (i : Bool) : fullSpeed n ν β i 0 = 0 := by
  simp only [fullSpeed,angle_prime_zero _ _ _ hb.le]
  have hh : inc (fun _ => (0:ℝ)) = fun _ => 0 := by funext j; cases j <;> simp [inc]
  simp [hh]

theorem log_near (n ν : ℕ) (hb : 0 < β) (i : Bool) :
    deriv (fun θ => Real.log (angled n ν β i θ)) =ᶠ[𝓝 0]
      fullSpeed n ν β i / angled n ν β i := by
  have hu : 0 < angled n ν β i 0 := by rw [angled_zero _ _ hb]; exact grand_pos n ν hb
  filter_upwards [(angled_deriv n ν hb i 0).continuousAt.eventually
    (lt_mem_nhds hu)] with θ hθ
  exact ((angled_deriv n ν hb i θ).log (ne_of_gt hθ)).deriv

theorem log_stationary (n ν : ℕ) (hb : 0 < β) (i : Bool) :
    HasDerivAt (fun θ => Real.log (angled n ν β i θ)) 0 0 := by
  have hu : 0 < angled n ν β i 0 := by rw [angled_zero _ _ hb]; exact grand_pos n ν hb
  simpa only [speed_zero n ν hb i,zero_div] using (angled_deriv n ν hb i 0).log hu.ne'

theorem full_response (n ν : ℕ) (hb : 0 < β) (i : Bool) :
    HasDerivAt (deriv fun θ => Real.log (angled n ν β i θ))
      (fullAccel n ν β i 0 / grand n ν β) 0 := by
  have hu : 0 < angled n ν β i 0 := by rw [angled_zero _ _ hb]; exact grand_pos n ν hb
  have h := ((angled_second n ν hb i 0).div (angled_deriv n ν hb i 0) hu.ne').congr_of_eventuallyEq
    (log_near n ν hb i)
  rw [speed_zero n ν hb i,zero_mul,sub_zero,angled_zero n ν hb i] at h
  convert h using 1
  have := grand_pos n ν hb
  field_simp

theorem moment_limit (n ν : ℕ) (hb : 0 < β) (i : Bool) :
    Tendsto (fun m => momentZ m n ν β i) atTop (𝓝 (modulus n ν β i * grand n ν β)) := by
  rw [modulus,(full_response n ν hb i).deriv,neg_mul,
    div_mul_cancel₀ _ (grand_pos n ν hb).ne']
  exact (inc_limit ((second_cost n ν hb.le i 0).sum (major_finite n ν hb))).neg

def stiffness (m n ν : ℕ) (β : ℝ) (i : Bool) := momentZ m n ν β i / partition m n ν β

theorem modulus_limit (n ν : ℕ) (hb : 0 < β) (i : Bool) :
    Tendsto (fun m => stiffness m n ν β i) atTop (𝓝 (modulus n ν β i)) := by
  have hh := (moment_limit n ν hb i).div (grand_limit n ν hb) (grand_pos n ν hb).ne'
  rw [mul_div_cancel_right₀ _ (grand_pos _ _ hb).ne'] at hh
  exact hh

end QXY.Bose
