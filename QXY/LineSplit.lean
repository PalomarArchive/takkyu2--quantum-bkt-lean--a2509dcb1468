module

public import QXY.Fraction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! An exact two-branch identity, tuned on the zero sector. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Rough

open QXY.Ray

variable {E : Type} [AddCommGroup E] [Module ℝ E] {w a W : E → ℝ} {t s : E} {b c q : ℝ}

theorem excess_period (d : ℕ) (c : ℝ) (h : LineLaw w t b)
    (hr : ∀ (x : E) (v : ℝ), w (x+s+v • t)*w x = w (x+v • t)*w (x+s))
    (hs : Period a s) : Period (excess d w t c a) s := by
  intro x
  rw [excess,hs,bias_eq h.mass hr h.pos,excess]

variable (d : ℕ) [NeZero d] (h : LineLaw w t b) (ht : Period a t) (ha : Density w a)
  (hW : ∀ u : ℝ, Period W (u • t))

include h ht ha hW

theorem free_count (c z : ℝ) :
    count w W (freed d t c a) z = c * gridMean d (bandMass w (slice W z a) t) := by
  have hw := hW 1
  rw [one_smul] at hw
  rw [count,slice_freed d c hW]
  exact (free_mass d h (slice_per ht hw z) (slice_density ha W z) c).tsum_eq

theorem total_count (c z : ℝ) :
    count w W (freed d t c a) z + count w W (excess d w t c a) z = count w W a z := by
  have hw := hW 1
  rw [one_smul] at hw
  have he : slice W z (excess d w t c a) = excess d w t c (slice W z a) := by
    funext x
    by_cases hx : W x = z <;> simp [slice,excess,hx]
  rw [free_count d h ht ha hW,count,he,massOf,
    (excess_mass d h (slice_per ht hw z) (slice_density ha W z) c).tsum_eq,add_sub_cancel]
  rfl

theorem total_score (c : ℝ) :
    score w W (freed d t c a) + score w W (excess d w t c a) = score w W a := by
  rw [score,score,score,add_add_add_comm,total_count d h ht ha hW,total_count d h ht ha hW]

theorem frequency (hq : q ≤ 1) (hb : 1-q ≤ b*b) :
    ∃ c, 0 ≤ c ∧ c ≤ b ∧
      count w W (freed d t c a) 0 = (1-q)*count w W a 0 ∧
      count w W (excess d w t c a) 0 = q*count w W a 0 := by
  suffices ∃ c, 0 ≤ c ∧ c ≤ b ∧ count w W (freed d t c a) 0 = (1-q)*count w W a 0 by
    obtain ⟨c,h₁,h₂,h₃⟩ := this
    exact ⟨c,h₁,h₂,h₃,by linarith [total_count d h ht ha hW c 0]⟩
  have hz := count_nn h.pos ha W 0
  rcases hz.eq_or_lt with hz|hz
  · exact ⟨0,le_rfl,h.rate.le,by rw [free_count d h ht ha hW,← hz,zero_mul,mul_zero]⟩
  let v := gridMean d (bandMass w (slice W 0 a) t)
  have hw := hW 1
  rw [one_smul] at hw
  have hv : b * count w W a 0 ≤ v := by
    have hh := slice_density ha W 0
    refine hasSum_le (fun x => ?_) (hh.total.hasSum.mul_left b)
      (fraction_mass d h (slice_per ht hw 0) hh)
    rw [mul_comm b]
    exact mul_le_mul_of_nonneg_left ((grid_const d b).symm.le.trans
      (grid_mono d fun u _ _ => (h.bounds x u).1)) (mul_nonneg (h.pos x).le (hh.nn x))
  have hp := lt_of_lt_of_le (mul_pos h.rate hz) hv
  refine ⟨(1-q)*count w W a 0 / v, div_nonneg
    (mul_nonneg (sub_nonneg.mpr hq) hz.le) hp.le, (div_le_iff₀ hp).mpr ?_, ?_⟩
  · refine (mul_le_mul_of_nonneg_right hb hz.le).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hv h.rate.le
  rw [free_count d h ht ha hW]
  exact div_mul_cancel₀ _ hp.ne'

end QXY.Rough
