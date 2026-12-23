module

public import QXY.NearRank
public import QXY.Dyadic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Interpolation to odd periods and aspect ratios up to eight. -/

@[expose] public section
noncomputable section

open Classical Matrix Filter Topology

namespace QXY

variable {m n l p : ℕ} {c b : ℝ}

theorem side_ne_zero (n : ℕ) : side n ≠ 0 := by unfold side; omega

theorem tm_real_limit (hc : 0 ≤ c) (m n p : ℕ) (v : ℝ) :
    Tendsto (fun k => ((TM m p k c v) ^ side n).trace.re)
      atTop (𝓝 (boxZ m c n p 0 v)) := by
  have h := Complex.continuous_re.continuousAt.tendsto.comp (tm_limit hc m n p v)
  exact h

theorem box_upper (hc : 0 ≤ c) (hn : Even (side n)) (hl : side n ≤ side l)
    (hb : 0 < b) (he : freeZ m c n p = b^side n) (v : ℝ) :
    boxZ m c l p 0 v ≤ b^side l := by
  have ht : Tendsto (fun z : ℝ => z) (𝓝[>] b) (𝓝 b) := nhdsWithin_le_nhds
  apply ge_of_tendsto (ht.pow (side l))
  filter_upwards [self_mem_nhdsWithin] with z hz
  have hlt : b < z := hz
  have hB : boxZ m c n p 0 v < z^side n := lt_of_le_of_lt (boxZ_le hc ..)
    (he.trans_lt (pow_lt_pow_left₀ hlt hb.le (side_ne_zero _)))
  apply le_of_tendsto (tm_real_limit hc m l p v)
  filter_upwards [(tm_real_limit hc m n p v).eventually_lt_const hB] with k hk
  exact (Complex.re_le_norm _).trans (trace_powers_le (tm_star m p k c v) hn (side_ne_zero _)
    (hb.trans hlt) hk.le hl)

theorem box_lower (hc : 0 ≤ c) (hn : Even (side n)) (hl : side n ≤ side l)
    (hl' : side l ≤ 8*side n) (hb : 0 < b) (he : freeZ m c n p = b^side n) (v : ℝ) :
    16 * (boxZ m c (twice n) p 0 v / freeZ m c n p ^ 2) - 15 ≤
      boxZ m c l p 0 v / b^side l := by
  rw [he,← pow_mul, mul_comm (side n) 2,← abs_of_pos (boxZ_pos m c l p 0 v)]
  have ht : Tendsto (fun z : ℝ => z) (𝓝[>] b) (𝓝 b) := nhdsWithin_le_nhds
  apply le_of_tendsto_of_tendsto
    (((tendsto_const_nhds.div (ht.pow (2*side n)) (pow_pos hb _).ne').const_mul 16).sub_const 15)
    (tendsto_const_nhds.div (ht.pow (side l)) (pow_pos hb _).ne')
  filter_upwards [self_mem_nhdsWithin] with z hz
  have hlt : b < z := hz
  have hB : boxZ m c n p 0 v < z^side n := lt_of_le_of_lt (boxZ_le hc ..)
    (he.trans_lt (pow_lt_pow_left₀ hlt hb.le (side_ne_zero _)))
  apply le_of_tendsto_of_tendsto
    ((((tm_real_limit hc m (twice n) p v).div_const (z^(2*side n))).const_mul 16).sub_const 15)
    ((tm_real_limit hc m l p v).abs.div_const (z^side l))
  filter_upwards [(tm_real_limit hc m n p v).eventually_lt_const hB] with k hk
  rw [side_twice]
  exact trace_powers_ge (tm_star m p k c v) hn (side_ne_zero _) (hb.trans hlt) hk.le hl hl'

theorem free_root (m n p : ℕ) (c : ℝ) : ∃ b : ℝ, 0 < b ∧ freeZ m c n p = b^side n :=
  ⟨_,Real.rpow_pos_of_pos (freeZ_pos ..) _,
    (Real.rpow_inv_natCast_pow (freeZ_pos ..).le (side_ne_zero _)).symm⟩

end QXY
