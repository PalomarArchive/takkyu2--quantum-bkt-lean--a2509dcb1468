module

public import QXY.BoseMoment
public import QXY.Increments
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Angular increments are bounded by increments of the same partition function with fourfold hopping. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Bose

open Matrix Filter Topology

variable {n ν : ℕ} {β : ℝ} {f : Page n → ℝ} {a b : ℝ} {F : ℕ → ℝ}

theorem Minor.sum_bound (h : Minor f) {g : Page n → ℝ} (hn : ∀ p, 0 ≤ g p)
    (ha : HasSum (fun p => g p * f p) a) (hb : HasSum (fun p => g p * cover p) b) :
    ‖a‖ ≤ b := by
  rw [← ha.tsum_eq]
  exact (norm_tsum_le_tsum_norm ha.summable.norm).trans
    (hasSum_le (fun p => h.dom p (hn p)) ha.summable.norm.hasSum hb)

theorem Minor.increments (h : Minor f) (hb : 0 ≤ β)
    (hF : ∀ m s, Height m ν s → HasSum (fun p => spiral m n ν s β p * f p) (F m)) :
    DeltaCost F (fun m => major m n ν β) := by
  rintro (_|j)
  · have hs := high_self 0 ν
    exact h.sum_bound (spiral_nn hs hb) (hF _ _ hs) (major_sum hs hb _)
  have hs := high_self (j+1) ν
  have hk := hs.drop (Nat.le_succ j)
  refine h.sum_bound (g := fun p => spiral (j+1) n ν (room (j+1) ν) β p -
    spiral j n ν (room (j+1) ν) β p)
    (fun p => sub_nonneg.mpr (spiral_le (Nat.le_succ _) hs hb p)) ?_ ?_
  · simpa only [inc,sub_mul] using (hF _ _ hs).sub (hF _ _ hk)
  simpa only [inc,sub_mul] using (major_sum hs hb n).sub (major_sum hk hb n)

theorem angle_cost (n ν : ℕ) (hb : 0 ≤ β) (i : Bool) (θ : ℝ) :
    DeltaCost (fun m => angle m n ν β i θ) (fun m => major m n ν β) :=
  (phase0_cost i θ).increments hb (fun _ _ hs => seam_sum hs hb n i θ)

theorem deriv_cost (n ν : ℕ) (hb : 0 ≤ β) (i : Bool) (θ : ℝ) :
    DeltaCost (fun m => deriv (angle m n ν β i) θ) (fun m => major m n ν β) :=
  (phase1_cost i θ).increments hb (fun _ _ hs => deriv_seam_sum hs hb n i θ)

theorem second_cost (n ν : ℕ) (hb : 0 ≤ β) (i : Bool) (θ : ℝ) :
    DeltaCost (fun m => deriv (deriv (angle m n ν β i)) θ) (fun m => major m n ν β) :=
  (phase2_cost i θ).increments hb (fun _ _ hs => second_seam_sum hs hb n i θ)

theorem major_finite (n ν : ℕ) (hb : 0 < β) : Summable (inc (fun m => major m n ν β)) := by
  refine inc_finite (major_mono n ν hb.le) ?_ (major_limit n ν hb)
  exact (trap_metz ν _ (traffic_pos 0 fun _ => mul_nonneg hb.le (by norm_num : (0:ℝ) ≤ 4))).positive.le

theorem angle_limit (n ν : ℕ) (hb : 0 < β) (i : Bool) (θ : ℝ) :
    Tendsto (fun m => angle m n ν β i θ) atTop (𝓝 (angled n ν β i θ)) := by
  have hs := (angle_cost n ν hb.le i θ).sum (major_finite n ν hb)
  rw [angled,inc_value hs]
  exact inc_limit hs

end QXY.Bose
