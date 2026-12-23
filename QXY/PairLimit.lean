module

public import QXY.BoxPair
public import QXY.CutFlow

/-! Pair insertions pass through the clock limit. An adjacent pair controls
the Hilbert-Schmidt factor for any cylinder of even length. -/

@[expose] public section
noncomputable section

open Classical Matrix Finset NormedSpace Filter Topology
open scoped Matrix.Norms.Operator

namespace QXY

variable {m n p t : ℕ} {c b z : ℝ}

theorem pair_limit (hc : 0 ≤ c) (m : ℕ) {x : Coord n} (hx : x ≠ 0)
    (y w : Coord p) (i j : Bool) :
    Tendsto (fun k => (TM m p k c 0 ^ (x.val-1) * insertionMat m k c w j *
      TM m p k c 0 ^ (side n-x.val-1) * insertionMat m k c y i).trace) atTop
      (𝓝 (pairTrace m c (0,y) (x,w) i j)) := by
  rw [pairTrace,boxGen_zero,← rename_trace (regroup m n p),map_mul,rename_exp,
    grouped_eq,map_mul,group_spin,group_spin]
  let A := here (0 : Coord n) (siteSpin m y i)
  let B := here x (siteSpin m w j)
  change Tendsto _ atTop (𝓝 (exp (grouped m c n p 0 0) * (tensor A * tensor B)).trace)
  rw [tensor_mul]
  have ht := (traceLinearMap (Coord n → Column m p) ℂ ℂ).continuous_of_finiteDimensional
    |>.continuousAt.tendsto.comp ((clockStep_limit m c n p 0 0).mul_const
      (tensor (fun u => A u * B u)))
  refine ht.congr' (Eventually.of_forall fun k => ?_)
  change (clockStep m c n p 0 0 k * tensor (fun u => A u * B u)).trace = _
  rw [clock_contract hc]
  exact double_site m k c hx y w i j

theorem hs_interval {D : Type} [Fintype D] [DecidableEq D] {T : Mat D ℂ}
    (h : T.IsHermitian) (X : Mat D ℂ) (t : ℕ) :
    hs (T^t * X) = (Xᴴ * T^(2*t) * X).trace.re := by
  rw [← hs_star,hs_trace,conjTranspose_conjTranspose,conjTranspose_mul,(h.pow t).eq,
    two_mul t,pow_add]
  simp only [Matrix.mul_assoc]

theorem adjacent_limit (hc : 0 ≤ c) (ht : side n = 2*t+2) (m : ℕ) (y : Coord p) (i : Bool) :
    Tendsto (fun k => hs (TM m p k c 0 ^ t * insertionMat m k c y i))
      atTop (𝓝 (pairTrace m c (0,y) ((1:Coord n),y) i (!i)).re) := by
  have : Fact (1 < side n) := ⟨by unfold side; omega⟩
  have h := Complex.continuous_re.continuousAt.tendsto.comp
    (pair_limit hc m (one_ne_zero_coord (n := n)) y y i (!i))
  refine h.congr' (Eventually.of_forall fun k => ?_)
  dsimp only [Function.comp_apply]
  rw [hs_interval (tm_star m p k c 0),insertionStar,ZMod.val_one,
    Nat.sub_self,pow_zero,one_mul,show side n - 1 - 1 = 2*t by omega]

theorem adjacent_bound (hc : 0 ≤ c) (ht : side n = 2*t+2) (hb : 0 < b)
    (he : freeZ m c n p = b ^ side n) (hz : b < z) (y : Coord p) (i : Bool) :
    ∀ᶠ k in atTop, BothSides (TM m p k c 0) (insertionMat m k c y i)
      t (cap m^2 * z^side n) := by
  have hlt (j : Bool) : (pairTrace m c (0,y) ((1:Coord n),y) j (!j)).re <
      cap m^2 * z^side n := by
    refine lt_of_le_of_lt ((Complex.re_le_norm _).trans (pairTrace_le ..)) ?_
    rw [he]
    exact mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hz hb.le (side_ne_zero _)) (pow_pos (cap_pos _) _)
  filter_upwards [(adjacent_limit hc ht m y i).eventually_lt_const (hlt i),
    (adjacent_limit hc ht m y (!i)).eventually_lt_const (hlt (!i))] with k hi hj
  refine ⟨hi.le,?_⟩
  rw [← hs_star,conjTranspose_mul,((tm_star m p k c 0).pow t).eq,insertionStar]
  exact hj.le

end QXY
