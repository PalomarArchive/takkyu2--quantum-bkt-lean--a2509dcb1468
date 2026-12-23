module

public import QXY.PairLimit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! From short-cylinder spectral bounds to the longer of the two coordinate distances. -/

@[expose] public section
noncomputable section

open Classical Matrix Filter Topology

namespace QXY

variable {m n l : ℕ} {J β c b r z : ℝ}

theorem cylinder_scale (hc : 0 ≤ c) (hr : 0 < r) (s : Scale m c r n l b)
    (hz : b < z) {x : Coord l} (hx : x ≠ 0) (y w : Coord l) (i j : Bool) :
    ‖pairTrace m c (0,y) (x,w) i j‖ ≤ 2 * cap m^2 *
      Real.exp (r + -r * rad x) * z^side l := by
  obtain ⟨t,ht⟩ : ∃ t : ℕ, side n = 2*t+2 := by
    obtain ⟨u,hu⟩ := s.even
    exact ⟨u-1,by unfold side at *; omega⟩
  have hzp := s.pos.trans hz
  have h₁ := tm_real_limit hc m n l 0
  have h₂ : boxZ m c n l 0 0 < z^side n :=
    s.root.trans_lt (pow_lt_pow_left₀ hz s.pos.le (side_ne_zero _))
  have hq := Real.exp_pos (-r)
  have hq' := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hr.le)
  have hp := ZMod.val_lt x
  have hx' := (ZMod.val_eq_zero x).not.mpr hx
  let a := x.val-1
  let d := side l-x.val-1
  have had : a+d+2 = side l := by unfold a d; omega
  have hmin : min a d + 1 = rad x := by unfold a d rad; omega
  have hl := s.size
  apply le_of_tendsto (pair_limit hc m hx y w i j).norm
  filter_upwards [out_bound hc s,h₁.eventually_lt_const h₂,
    adjacent_bound hc ht s.pos s.root hz y i,
    adjacent_bound hc ht s.pos s.root hz w j] with k ho hb hy hw
  have htm := hbound_trace (tm_star m l k c 0) s.even (side_ne_zero _) hzp hb.le
  have hout := hbound_trace (outTM_star m l k c) s.even (side_ne_zero _)
    (mul_pos s.pos hq) ho
  have hout' := hout.mono (mul_pos s.pos hq).le (mul_le_mul_of_nonneg_right hz.le hq.le)
  refine (flow_trace_bound (a := a) (b := d) hzp hq hq' htm hout' (by positivity)
    hw hy (by omega)).trans_eq ?_
  have hm : (Real.exp (-r))^(min a d) = Real.exp (r + -r*rad x) := by
    rw [← Real.exp_nat_mul,← hmin,Nat.cast_add,Nat.cast_one]
    ring_nf
  rw [hm,show z^side l = z^(a+d-2*t)*z^side n by rw [← pow_add,show a+d-2*t+side n = side l by omega]]
  ring

theorem cylinder_limit (hc : 0 ≤ c) (hr : 0 < r) (s : Scale m c r n l b)
    {x : Coord l} (hx : x ≠ 0) (y w : Coord l) (i j : Bool) :
    ‖pairTrace m c (0,y) (x,w) i j‖ ≤ 4 * cap m^2 *
      Real.exp (r + -r * rad x) * freeZ m c l l := by
  have ht : Tendsto (fun z : ℝ => z) (𝓝[>] b) (𝓝 b) := nhdsWithin_le_nhds
  refine le_trans (b := 2*cap m^2*Real.exp (r + -r * rad x)*b^side l) ?_ ?_
  · apply ge_of_tendsto ((ht.pow (side l)).const_mul _)
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact cylinder_scale hc hr s hz hx y w i j
  linarith only [mul_le_mul_of_nonneg_left s.long
    (mul_nonneg (sq_nonneg (cap m)) (Real.exp_pos (r + -r * rad x)).le)]

def pairConstant (m : ℕ) (r : ℝ) := 4 * cap m^2 * Real.exp r

theorem pair_coord (hc : 0 ≤ c) (hr : 0 < r) (s : Scale m c r n l b)
    (x : Site l) (i j : Bool) :
    ‖pairTrace m c 0 x i j‖ ≤ pairConstant m r * Real.exp (-r * rad x.1) * freeZ m c l l := by
  by_cases hx : x.1 = 0
  · refine (pairTrace_le ..).trans ?_
    rw [hx,rad,ZMod.val_zero,min_eq_left (Nat.zero_le _),Nat.cast_zero,mul_zero,
      Real.exp_zero,mul_one,pairConstant]
    apply mul_le_mul_of_nonneg_right _ (freeZ_pos ..).le
    linarith only [le_mul_of_one_le_right (sq_nonneg (cap m)) (Real.one_le_exp_iff.mpr hr.le),
      sq_nonneg (cap m)]
  simpa only [pairConstant,Real.exp_add,← mul_assoc] using!
    cylinder_limit hc hr s hx 0 x.2 i j

theorem scale_G (hJ : 0 < J) (hβ : 0 < β) (hr : 0 < r) (s : Scale m (β*J) r n l b)
    (x : Site l) : G m J β x ≤ pairConstant m r * Real.exp (-r * R x) := by
  apply le_of_mul_le_mul_right _ (Z_pos hJ.le hβ.le m l)
  refine (le_abs_self _).trans ?_
  rw [← Real.norm_eq_abs,← Complex.norm_real,← square_pair,square_free,R]
  have hc := (mul_pos hβ hJ).le
  rcases le_total (rad x.1) (rad x.2) with hx|hx
  · rw [max_eq_right hx,pairTrace_swap]
    exact pair_coord hc hr s x.swap false true
  rw [max_eq_left hx]
  exact pair_coord hc hr s x false true

end QXY
