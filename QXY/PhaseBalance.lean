module

public import QXY.SplitPhase
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Conservation by winding class and choice of the common branching probability. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Ray

variable {E : Type} {w a W : E → ℝ}

def slice (W : E → ℝ) (z : ℝ) (a : E → ℝ) (x : E) := if W x = z then a x else 0

def count (w W a : E → ℝ) (z : ℝ) := massOf w (slice W z a)

def score (w W a : E → ℝ) := count w W a 1 + count w W a (-1)

theorem slice_density (ha : Density w a) (W : E → ℝ) (z : ℝ) : Density w (slice W z a) := by
  refine ⟨fun x => ?_, ?_⟩
  · unfold slice
    split
    · exact ha.nn x
    exact le_rfl
  refine (ha.total.indicator {x | W x = z}).congr fun x => ?_
  simp [Set.indicator,slice]

theorem count_nn (hw : ∀ x, 0 < w x) (ha : Density w a) (W : E → ℝ) (z : ℝ) :
    0 ≤ count w W a z :=
  tsum_nonneg fun x => mul_nonneg (hw x).le ((slice_density ha W z).nn x)

theorem score_nn (hw : ∀ x, 0 < w x) (ha : Density w a) (W : E → ℝ) :
    0 ≤ score w W a := add_nonneg (count_nn hw ha W _) (count_nn hw ha W _)

variable [AddCommGroup E] [Module ℝ E] {t : E} {b c q : ℝ} {d : ℕ}

omit [Module ℝ E] in
theorem slice_per (ht : Period a t) (hW : Period W t) (z : ℝ) :
    Period (slice W z a) t := by
  intro x
  rw [slice,slice,hW,ht]

theorem slice_freed (d : ℕ) (c : ℝ) (hW : ∀ u : ℝ, Period W (u • t)) (z : ℝ) (a : E → ℝ) :
    slice W z (freed d t c a) = freed d t c (slice W z a) := by
  funext x
  have h : ∀ u : ℝ, W (x-u • t) = W x := fun u => by
    rw [← hW u (x-u • t),sub_add_cancel]
  by_cases hx : W x = z <;> simp [slice,freed,gridMean,h,hx]

theorem slice_held (d : ℕ) (c : ℝ) (w W a : E → ℝ) (t : E) (z : ℝ) :
    slice W z (held d w t c a) = held d w t c (slice W z a) := by
  funext x
  by_cases hx : W x = z <;> simp [slice,held,hx]

theorem count_freed (d : ℕ) [NeZero d] (hs : Smooth w t b) (ht : Period a t)
    (ha : Density w a) (hW : ∀ u : ℝ, Period W (u • t)) (c z : ℝ) :
    count w W (freed d t c a) z = c * gridMean d (bandMass w (slice W z a) t) := by
  have hw := hW 1
  rw [one_smul] at hw
  rw [count,slice_freed d c hW]
  exact (freed_sum d hs (slice_per ht hw z) (slice_density ha W z) c).tsum_eq

theorem count_split (d : ℕ) [NeZero d] (hs : Smooth w t b) (ht : Period a t)
    (ha : Density w a) (hW : ∀ u : ℝ, Period W (u • t)) (c z : ℝ) :
    count w W (freed d t c a) z + count w W (held d w t c a) z = count w W a z := by
  have hw := hW 1
  rw [one_smul] at hw
  rw [count_freed d hs ht ha hW, count,slice_held,massOf,
    (held_sum d hs (slice_per ht hw z) (slice_density ha W z) c).tsum_eq,add_sub_cancel]
  rfl

theorem score_split (d : ℕ) [NeZero d] (hs : Smooth w t b) (ht : Period a t)
    (ha : Density w a) (hW : ∀ u : ℝ, Period W (u • t)) (c : ℝ) :
    score w W (freed d t c a) + score w W (held d w t c a) = score w W a := by
  rw [score,score,score,add_add_add_comm,count_split d hs ht ha hW,count_split d hs ht ha hW]

theorem tune (d : ℕ) [NeZero d] (hs : Smooth w t b) (ht : Period a t)
    (ha : Density w a) (hW : ∀ u : ℝ, Period W (u • t)) (hq : q ≤ 1) (hb : 1-q ≤ b*b) :
    ∃ c, 0 ≤ c ∧ c ≤ b ∧
      count w W (freed d t c a) 0 = (1-q)*count w W a 0 ∧
      count w W (held d w t c a) 0 = q*count w W a 0 := by
  suffices ∃ c, 0 ≤ c ∧ c ≤ b ∧ count w W (freed d t c a) 0 = (1-q)*count w W a 0 by
    obtain ⟨c,h₁,h₂,h₃⟩ := this
    exact ⟨c,h₁,h₂,h₃,by linarith [count_split d hs ht ha hW c 0]⟩
  have hz := count_nn hs.pos ha W 0
  rcases hz.eq_or_lt with hz|hz
  · exact ⟨0,le_rfl,hs.rate.le,by rw [count_freed d hs ht ha hW,← hz,zero_mul,mul_zero]⟩
  let v := gridMean d (bandMass w (slice W 0 a) t)
  have hw := hW 1
  rw [one_smul] at hw
  have hv : b * count w W a 0 ≤ v :=
    band_lower d hs (slice_per ht hw 0) (slice_density ha W 0)
  have hp := lt_of_lt_of_le (mul_pos hs.rate hz) hv
  refine ⟨(1-q)*count w W a 0 / v, div_nonneg
    (mul_nonneg (sub_nonneg.mpr hq) hz.le) hp.le, (div_le_iff₀ hp).mpr ?_, ?_⟩
  · refine (mul_le_mul_of_nonneg_right hb hz.le).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hv hs.rate.le
  rw [count_freed d hs ht ha hW]
  exact div_mul_cancel₀ _ hp.ne'

omit [Module ℝ E] in
theorem moved_count (ha : Density w a) (ht : Period a t)
    {z : ℝ} (hW : ∀ x, W (x+t) = W x + z) :
    HasSum (fun x => w (x+t) * slice W 0 a x) (count w W a z) := by
  refine ((Equiv.addRight t).hasSum_iff.mpr (slice_density ha W z).total.hasSum).congr_fun
    fun x => ?_
  change _ = w (x+t) * slice W z a (x+t)
  simp [slice,hW,ht x]

theorem unit_winding (ha : Density w a) (hs : Smooth w t b)
    (ht : Period a t) (hW : ∀ x, W (x+t) = W x + 1) :
    2*b*count w W a 0 ≤ score w W a := by
  have h₁ : ∀ x, W (x + -t) = W x + -1 := fun x => by
    simpa only [neg_add_cancel_right,← sub_eq_add_neg,sub_add_cancel] using
      eq_sub_of_add_eq (hW (x-t)).symm
  have h₂ : Period a (-t) := fun x => by rw [← ht (x + -t),neg_add_cancel_right]
  let h := (moved_count ha ht hW).add (moved_count ha h₂ h₁)
  refine hasSum_le (fun x => ?_) ((slice_density ha W 0).total.hasSum.mul_left (2*b)) h
  have u := hs.center x 1 (by norm_num) le_rfl
  rw [one_smul,sub_self,zero_smul,add_zero,sub_eq_add_neg] at u
  simpa only [mul_assoc, add_mul] using mul_le_mul_of_nonneg_right u ((slice_density ha W 0).nn x)

end QXY.Ray
