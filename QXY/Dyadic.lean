module

public import QXY.Doubling
public import QXY.Stiffness
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A scale below any sufficiently large target period, with arbitrarily small prefactor. -/

@[expose] public section
noncomputable section

open Classical Finset Filter Topology

namespace QXY

variable {m n : ℕ} {c r J β a : ℝ} {i : Bool}

theorem double_below (hc : 0 ≤ c) (hn : Even (side n)) (hr : 0 ≤ r)
    (h : dropX m c n n ≤ alpha * Real.exp (-r * side n)) :
    dropX m c (twice n) (twice n) ≤ alpha * Real.exp (-r * side (twice n)) := by
  have ha : dropX m c n n ≤ alpha := h.trans (mul_le_of_le_one_right alpha_pos.le
    (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hr) (side_pos _).le)))
  refine le_of_mul_le_mul_left ((double_alpha hc hn ha).trans ?_) alpha_pos
  refine (pow_le_pow_left₀ (dropX_range hc ..).1 h 2).trans_eq ?_
  rw [side_twice,Nat.cast_mul,Nat.cast_ofNat,
    show -r * (2 * (side n:ℝ)) = -r * side n + -r * side n by ring, Real.exp_add]
  ring

theorem dyadic_cover (hc : 0 ≤ c) (hr : 0 ≤ r) {b : ℕ} (hb : Even (side b))
    (h : dropX m c b b ≤ alpha * Real.exp (-r * side b)) {l : ℕ} (hl : b ≤ l) :
    ∃ n, Even (side n) ∧ side n ≤ side l ∧ side l ≤ 2*side n ∧
      dropX m c n n ≤ alpha * Real.exp (-r * side n) := by
  let s := (range (l+1)).filter (fun j => Even (side j) ∧
    dropX m c j j ≤ alpha * Real.exp (-r * side j))
  obtain ⟨n,hn,hmax⟩ := s.exists_max_image side
    ⟨b,mem_filter.mpr ⟨mem_range.mpr (by omega),hb,h⟩⟩
  obtain ⟨he,hb',hg⟩ := mem_filter.mp hn
  have hx := mem_range.mp he
  refine ⟨n,hb',by unfold side; omega,?_,hg⟩
  by_contra! hlt
  have hh : side (twice n) < side l := by rwa [side_twice]
  have hx' := hmax (twice n) (mem_filter.mpr ⟨mem_range.mpr (by unfold side at hh; omega),
    by rw [side_twice]; exact even_two_mul _,double_below hc hb' hr hg⟩)
  rw [side_twice] at hx'
  unfold side at hx'
  omega

theorem good_scales (hJ : 0 < J) (hβ : 0 < β) (hr : 0 < r)
    (hm : r < mass m J β i) (ha : 0 < a) :
    ∀ᶠ l : ℕ in atTop, ∃ n, Even (side n) ∧ side n ≤ side l ∧ side l ≤ 2*side n ∧
      dropX m (β*J) n n ≤ a * Real.exp (-r * side n) := by
  obtain ⟨s,hs,hsm⟩ := exists_between hm
  obtain ⟨k,hk⟩ := (lt_mass_iff hJ hβ).mp hsm
  rw [square_drop] at hk
  have ht : Tendsto (fun n : ℕ => (r-s) * (side n:ℝ)) atTop atBot :=
    (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 4)).const_mul_atTop_of_neg
      (sub_neg.mpr hs)
  obtain ⟨b,hb⟩ := eventually_atTop.1 ((Real.tendsto_exp_atBot.comp ht).eventually
    (gt_mem_nhds (div_pos ha alpha_pos)))
  filter_upwards [eventually_ge_atTop (2*k),eventually_ge_atTop (2*side b)] with l hl hbl
  obtain ⟨n,hn,hnl,hln,hd⟩ := dyadic_cover (mul_pos hβ hJ).le (hr.trans hs).le
    (show Even (side (2*k)) from ⟨k+2,by unfold side; omega⟩) hk.le hl
  refine ⟨n,hn,hnl,hln,hd.trans ?_⟩
  have he : Real.exp ((r-s) * (side n:ℝ)) < a / alpha := hb n (by unfold side at *; omega)
  rw [show -s * (side n:ℝ) = (r-s)*side n + -r*side n by ring,Real.exp_add,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by rw [mul_comm]; exact ((lt_div_iff₀ alpha_pos).mp he).le)
    (Real.exp_pos _).le

end QXY
