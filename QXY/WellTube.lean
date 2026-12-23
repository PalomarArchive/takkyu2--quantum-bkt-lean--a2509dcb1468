module

public import QXY.FullAmp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Variation of the integrated repulsion inside a tube. Far from the mean, halving it pays for a defect. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Bose

open QXY.Ray

variable {m n ν d : ℕ} {p : Settings} {v b a : ℝ} {s : Script n d} {x : Site n}

def highCost (p : Settings) (ν : ℕ) (v : ℝ) :=
  (|v-ν| + rangeSize p)^2

def lowCost (p : Settings) (ν : ℕ) (v : ℝ) :=
  |v-ν|^2 - 2*|v-ν| * rangeSize p

theorem lower_well (ν : ℕ) (hb : |b-v| ≤ rangeSize p) : lowCost p ν v ≤ (b-ν)^2 := by
  have he := (abs_sub_le v b (ν:ℝ))
  rw [abs_sub_comm v b] at he
  have hz : 0 ≤ |b-ν| - |v-ν| + rangeSize p := by linarith
  rw [lowCost,← sq_abs (b-ν)]
  nlinarith [mul_nonneg (abs_nonneg (v-ν)) hz,sq_nonneg (|b-ν|-|v-ν|)]

theorem higher_well (ν : ℕ) (hb : |b-v| ≤ rangeSize p) : (b-ν)^2 ≤ highCost p ν v := by
  rw [highCost,← sq_abs (b-ν)]
  exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sub_le b v _).trans
    (by linarith)) _

theorem range_cost (p : Settings) (ν : ℕ) (r : Digit m) : lowCost p ν r.val ≤ room m ν := by
  rw [lowCost,sq_abs]
  exact (sub_le_self _ (mul_nonneg (by positivity) (range_pos p).le)).trans
    ((high_self m ν).bounds r)

theorem residence_lo (ht : Tube p x s) (ha : 0 ≤ a) (m ν : ℕ) (v : ℝ) :
    Real.exp (-(duration ν p.t)*(a*highCost p ν v)) ≤ residence m ν p.t x s v a :=
  residence_lower p.positive.le ha (fun r i =>
    mul_le_mul_of_nonneg_left (higher_well ν (tube_levels ht v r i)) ha)

theorem residence_hi (ht : Tube p x s) (ν : ℕ) (r : Digit m) :
    residence m ν p.t x s r.val 1 ≤ Real.exp (-(duration ν p.t)*lowCost p ν r.val) :=
  residence_upper p.positive.le zero_le_one (range_cost p ν r)
    (fun b i => by rw [one_mul]; exact lower_well ν (tube_levels ht _ b i))

theorem variation (h : Stable p ν) (hv : inBand p ν v) :
    duration ν p.t * (highCost p ν v - lowCost p ν v) ≤ p.ξ := by
  have hr := range_pos p
  have hν := h.pos
  have hf := fraction_pos p
  have hp := p.positive
  have hu : highCost p ν v - lowCost p ν v ≤ 5*margin p ν*rangeSize p := by
    unfold highCost lowCost
    unfold inBand at hv
    linarith [mul_le_mul_of_nonneg_right hv hr.le,mul_le_mul_of_nonneg_right h.band hr.le,
      sq_nonneg (rangeSize p)]
  refine (mul_le_mul_of_nonneg_left hu h.time_pos.le).trans ?_
  rw [duration,margin,show p.t * (ν:ℝ)⁻¹ * (5 * (fraction p * ν) * rangeSize p) =
    5*p.t*fraction p*rangeSize p by field_simp]
  linarith [fraction_le p,show 0 ≤ p.t*fraction p*rangeSize p by positivity]

theorem far_cost (h : Stable p ν) (hv : ¬inBand p ν v) :
    (p.K:ℝ)/2 ≤ duration ν p.t * (lowCost p ν v - 1/2*highCost p ν v) := by
  have hr := range_pos p
  have hν := h.pos
  have hf := fraction_pos p
  have hm : 0 < margin p ν := mul_pos hf hν
  have hh : margin p ν ≤ |v-ν| := (lt_of_not_ge hv).le
  have hl : margin p ν^2/4 ≤ lowCost p ν v - 1/2*highCost p ν v := by
    have ht : 32*rangeSize p ≤ |v-ν| := h.band.trans hh
    unfold highCost lowCost
    linarith [pow_le_pow_left₀ hm.le hh 2,
      mul_le_mul_of_nonneg_right ht (abs_nonneg (v-ν)),mul_le_mul_of_nonneg_right ht hr.le,
      sq_nonneg (v-ν),sq_nonneg |v-ν|]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hl h.time_pos.le)
  rw [duration,margin,show p.t * (ν:ℝ)⁻¹ * ((fraction p * ν)^2 / 4) =
    p.t * fraction p^2 * ν / 4 by field_simp]
  linarith [h.bill,Nat.cast_nonneg (α:=ℝ) p.K]

def minimumStay (p : Settings) (ν : ℕ) (v : ℝ) :=
  Real.exp (-(duration ν p.t)*highCost p ν v)

theorem stay_close (h : Stable p ν) (r : Digit m) (hv : inBand p ν r.val)
    (hf : Few p.K x s) :
    (1-p.ξ) * residence m ν p.t x s r.val 1 ≤ minimumStay p ν r.val := by
  refine (mul_le_mul ((show 1-p.ξ ≤ Real.exp (-p.ξ) by linarith [Real.add_one_le_exp (-p.ξ)]))
    (residence_hi (few_tube p hf) ν r) (residence_nn p.positive.le ..) (Real.exp_pos _).le).trans ?_
  rw [minimumStay,← Real.exp_add,Real.exp_le_exp]
  linarith [variation h hv]

theorem stay_far (h : Stable p ν) (r : Digit m) (hv : ¬inBand p ν r.val)
    (hf : Few p.K x s) :
    Real.exp ((p.K:ℝ)/2) * residence m ν p.t x s r.val 1 ≤ residence m ν p.t x s r.val (1/2) := by
  have ht := few_tube p hf
  refine (mul_le_mul_of_nonneg_left (residence_hi ht ν r) (Real.exp_pos _).le).trans
    (le_trans ?_ (residence_lo ht (by norm_num : (0:ℝ) ≤ 1/2) m ν _))
  rw [← Real.exp_add,Real.exp_le_exp]
  linarith [far_cost h hv]

end QXY.Bose
