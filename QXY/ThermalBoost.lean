module

public import QXY.BoseBoost
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Local pressure charge on a time interval via two-block reflection. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Bose

open QXY.Ray Matrix NormedSpace QXY.Mark

variable {m n ν : ℕ} {β a c r : ℝ}

theorem mixed_pressure {A B : Op m n} (ha : 0 < a) (he : c = β-a) (hle : a ≤ β)
    (hs : (β • A).IsSymm) (ht : (β • B).IsSymm)
    (hh : (exp (β • B)).trace ≤ Real.exp (r*β) * (exp (β • A)).trace) :
    (exp (a • B) * exp (c • A)).trace ≤ Real.exp (r*a) * (exp (β • A)).trace := by
  have hb := ha.trans_le hle
  have hu : (β • (B - r • (1 : Op m n))).IsSymm := by
    rw [smul_sub,smul_smul]
    exact ht.sub (isSymm_one.smul _)
  have hg := chip_pair (β • (B - r • (1 : Op m n))) (β • A)
    (div_nonneg ha.le hb.le) ((div_le_one hb).mpr hle)
  rw [smul_smul,div_mul_cancel₀ _ hb.ne',smul_smul,sub_mul,div_mul_cancel₀ _ hb.ne',
    one_mul,← he,trim,Matrix.smul_mul,trace_smul,smul_eq_mul,Real.exp_neg,
    inv_mul_le_iff₀ (Real.exp_pos _),symm_fixed hs,symm_fixed hu] at hg
  refine hg.trans (mul_le_mul_of_nonneg_left (max_le ?_ le_rfl) (Real.exp_pos _).le)
  rw [trim,trace_smul,smul_eq_mul,Real.exp_neg,inv_mul_le_iff₀ (Real.exp_pos _)]
  exact hh

theorem slab_boost (hm : ν ≤ m+1) (hν : 100000001 ≤ ν) (hb : 1 ≤ β)
    {t : ℝ} (ht : 0 < t) (hsmall : t ≤ ν) (S : Finset (Site n)) :
    (exp (duration ν t • boost m ν S)*exp ((β-duration ν t) • baseBox m n ν)).trace ≤
      Real.exp (100000000000*t*S.card) * partition m n ν β := by
  have hv : 0 < (ν:ℝ) := by exact_mod_cast (show 0 < ν by omega)
  have hp : 0 < β := by linarith
  have hh := boost_confinement hm hp S
  have ht' : 0 < duration ν t := mul_pos ht (inv_pos.mpr hv)
  have hk : duration ν t ≤ β := le_trans (by rw [duration,← div_eq_mul_inv]; exact (div_le_one hv).mpr hsmall) hb
  have hs : (β • boost m ν S).IsSymm := by rw [boost,field_scale]; exact hh.symm
  have hq : Metz (β • boost m ν S) := by rw [boost,field_scale]; exact hh.metz
  have hx := cost_bottom (bath_metz m n ν hp.le) hq (bath_symm ..) hs (thermal_cost hm hν hb S)
  have hβ : β • baseBox m n ν = bath m n ν β := field_standard ..
  have htβ := bath_symm m n ν β
  rw [← hβ] at hx htβ
  have hu := mixed_pressure ht' rfl hk htβ hs hx
  rw [hβ,show 100000000000*(ν:ℝ)*S.card * duration ν t = 100000000000*t*S.card by
    rw [duration]; field_simp] at hu
  exact hu

end QXY.Bose
