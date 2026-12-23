module

public import QXY.SlabTails
public import QXY.Reservoir
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Eventually the actual clock processes meet the uniform color estimate, with the exterior traced out. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Bose

open QXY.Ray Matrix NormedSpace Filter Topology

variable {p : Settings} {m n ν : ℕ} {β : ℝ}

theorem short_enough (h : Stable p ν) (hb : 1 ≤ β) : 0 ≤ β-duration ν p.t := by
  rw [sub_nonneg,duration,← div_eq_mul_inv]
  exact le_trans ((div_le_one h.pos).mpr h.time) hb

theorem slab_total (h : Stable p ν) (hb : 1 ≤ β) (m n : ℕ) (i : Bool) :
    Tendsto (fun d => ∑' z : Ray.Trial (reservoir m n ν (short_enough h hb) i) d,
      process p ν (reservoir m n ν (short_enough h hb) i) none z)
      atTop (𝓝 (partition m n ν β)) := by
  have he := joint_total p.positive.le (default_env n) ν none
    (reservoir m n ν (short_enough h hb) i)
  rw [close_part,sub_add_cancel] at he
  exact he

theorem tilted_small (h : Stable p ν) (hb : 1 ≤ β) (hm : 2*ν ≤ m)
    (i : Bool) (S : Finset (Site n)) (hs : S.Nonempty) :
    outcome ν (duration ν p.t) (relaxed S) (speedUp 1 S) none
      (reservoir m n ν (short_enough h hb) i) <
      Real.exp ((p.K:ℝ)/2*S.card) * (tiny^S.card * partition m n ν β) := by
  have hk := slab_boost (show ν ≤ m+1 by omega) (show 100000001 ≤ ν by have := h.size; omega)
    hb p.positive h.time S
  have he : outcome ν (duration ν p.t) (relaxed S) (speedUp 1 S) none
      (reservoir m n ν (short_enough h hb) i) =
      (exp (duration ν p.t • boost m ν S)*exp ((β-duration ν p.t) • baseBox m n ν)).trace := by
    simp only [outcome,endOp,mul_one]
    exact close_trace (short_enough h hb) ν _
  rw [he,← mul_assoc]
  refine hk.trans_lt (mul_lt_mul_of_pos_right ?_ (partition_pos _ _ _ (by linarith)))
  rw [mul_comm (Real.exp _),← div_lt_iff₀ (Real.exp_pos _),← Real.exp_sub,
    ← sub_mul,mul_comm _ (S.card:ℝ),Real.exp_nat_mul]
  exact pow_lt_pow_left₀ h.ample.2 (Real.exp_pos _).le (card_pos.mpr hs).ne'

theorem slab_regular (h : Stable p ν) (hb : 1 ≤ β) (hm : 2*ν ≤ m) (n : ℕ) (i : Bool) :
    ∀ᶠ d in atTop, Regular p ν (reservoir m n ν (short_enough h hb) i) d := by
  let E := reservoir m n ν (short_enough h hb) i
  have he := slab_total h hb m n i
  refine Eventually.and (he.eventually (lt_mem_nhds (partition_pos m n ν (by linarith)))) ?_
  unfold Light
  rw [eventually_all]
  intro S
  rcases S.eq_empty_or_nonempty with hs|hs
  · subst S
    exact Eventually.of_forall fun d => by simp [AllIn,bit]
  have ht := joint_total p.positive.le (boosted_env S) ν none E
  filter_upwards [ht.eventually_lt ((he.const_mul _).const_mul _) (tilted_small h hb hm i S hs)]
    with d hd
  exact le_of_mul_le_mul_left ((untypical_total h E S d).trans hd.le) (Real.exp_pos _)

end QXY.Bose
