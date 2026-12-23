module

public import QXY.Growth
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Monotone convergence at fixed volume, without fixing the total number of bosons. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Bose

open Matrix NormedSpace Filter Topology

variable {n ν : ℕ} {β : ℝ}

theorem fixed_limit {f : ℕ → ℝ} (h : Monotone f) {C : ℝ}
    (hu : ∀ᶠ m in atTop, f m ≤ C) : Tendsto f atTop (𝓝 (limUnder atTop f)) := by
  have hb : BddAbove (Set.range f) := by
    refine ⟨C,?_⟩
    rintro _ ⟨m,rfl⟩
    obtain ⟨k,hk,he⟩ := (hu.and (eventually_ge_atTop m)).exists
    exact (h he).trans hk
  have hi := tendsto_atTop_ciSup h hb
  rwa [hi.limUnder_eq]

theorem grand_limit (n ν : ℕ) (hb : 0 < β) :
    Tendsto (fun m => partition m n ν β) atTop (𝓝 (grand n ν β)) := by
  apply fixed_limit (partition_mono n ν hb.le) (C := upperZ n ν β)
  filter_upwards [eventually_ge_atTop ν] with m hm
  exact partition_ub (by omega) hb n

theorem grand_lb (n ν : ℕ) (hb : 0 < β) : 1 ≤ grand n ν β := by
  apply ge_of_tendsto (grand_limit n ν hb)
  filter_upwards [eventually_ge_atTop ν] with m hm
  exact partition_lb (by omega) hb.le _

theorem grand_pos (n ν : ℕ) (hb : 0 < β) : 0 < grand n ν β :=
  zero_lt_one.trans_le (grand_lb _ _ hb)

theorem numerator_limit (ν : ℕ) (hb : 0 < β) (x : Site n) :
    Tendsto (fun m => numerator m ν β x) atTop (𝓝 (green ν β x * grand n ν β)) := by
  rw [green,div_mul_cancel₀ _ (grand_pos n ν hb).ne']
  apply fixed_limit (numerator_mono ν hb.le x) (C := 16*scale ν β * upperZ n ν β)
  filter_upwards [eventually_ge_atTop ν] with m hm
  exact (num_le (by omega : ν ≤ m+1) hb x).trans
    (mul_le_mul_of_nonneg_left (partition_ub (by omega) hb _)
      (mul_nonneg (by norm_num) (scale_pos ..).le))

def equalTime (m ν : ℕ) (β : ℝ) (x : Site n) :=
  numerator m ν β x / partition m n ν β

theorem green_limit (ν : ℕ) (hb : 0 < β) (x : Site n) :
    Tendsto (fun m => equalTime m ν β x) atTop (𝓝 (green ν β x)) := by
  simpa only [mul_div_cancel_right₀ _ (grand_pos n ν hb).ne',equalTime] using!
    (numerator_limit ν hb x).div (grand_limit n ν hb) (grand_pos n ν hb).ne'

theorem green_nn (ν : ℕ) (hb : 0 < β) (x : Site n) : 0 ≤ green ν β x :=
  ge_of_tendsto (green_limit ν hb x) (Eventually.of_forall fun m =>
    div_nonneg (num_nn m ν hb.le x) (partition_pos m n ν hb.le).le)

end QXY.Bose
