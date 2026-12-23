module

public import QXY.GridMean
import Mathlib.Tactic.Module
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Splitting off finite translates of an integer constraint. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Ray

variable {E : Type} [AddCommGroup E] [Module ℝ E] {w a : E → ℝ} {t : E}
  {b c : ℝ} {d : ℕ} [NeZero d]

def Period (a : E → ℝ) (t : E) := ∀ x, a (x+t) = a x

structure Density (w a : E → ℝ) : Prop where
  nn : ∀ x, 0 ≤ a x
  total : Summable fun x => w x * a x

def massOf (w a : E → ℝ) := ∑' x, w x * a x

def along (w a : E → ℝ) (t : E) (u : ℝ) (x : E) := w (x + u • t) * a x

def bandMass (w a : E → ℝ) (t : E) (u : ℝ) := ∑' x, along w a t u x

structure Smooth (w : E → ℝ) (t : E) (b : ℝ) : Prop where
  pos : ∀ x, 0 < w x
  rate : 0 < b
  edge : ∀ x (u : ℝ), 0 ≤ u → u ≤ 1 → b * w (x+u • t) ≤ (1-u)*w x + u*w (x+t)
  center : ∀ x (u : ℝ), 0 ≤ u → u ≤ 1 →
    2*b*w x ≤ w (x+u • t) + w (x+(1-u) • t - t)

omit [Module ℝ E] in
theorem along_end (ht : Period a t) (ha : Density w a) :
    HasSum (fun x => w (x+t)*a x) (massOf w a) := by
  refine ((Equiv.addRight t).hasSum_iff.mpr ha.total.hasSum).congr_fun fun x => ?_
  symm
  change w (x+t)*a (x+t) = _
  rw [ht x]

omit [Module ℝ E] in
theorem affine_sum (ht : Period a t) (ha : Density w a) (u : ℝ) :
    HasSum (fun x => ((1-u)*w x + u*w (x+t))*a x) (massOf w a) := by
  have h := (ha.total.hasSum.mul_left (1-u)).add ((along_end ht ha).mul_left u)
  change HasSum _ ((1-u)*massOf w a + u*massOf w a) at h
  rw [show (1-u)*massOf w a + u*massOf w a = massOf w a by ring] at h
  exact h.congr_fun fun x => by ring

theorem along_sum (hs : Smooth w t b) (ht : Period a t) (ha : Density w a)
    {u : ℝ} (hu : 0 ≤ u) (hv : u ≤ 1) : HasSum (along w a t u) (bandMass w a t u) := by
  apply Summable.hasSum
  refine Summable.of_nonneg_of_le (fun x => mul_nonneg (hs.pos _).le (ha.nn x))
    (fun x => ?_) ((affine_sum ht ha u).summable.div_const b)
  rw [le_div_iff₀ hs.rate, mul_comm _ b, along, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hs.edge x u hu hv) (ha.nn x)

theorem reverse_along (ht : Period a t) {u : ℝ}
    (h : HasSum (along w a t u) (bandMass w a t u)) :
    HasSum (fun x => w (x+u • t-t)*a x) (bandMass w a t u) := by
  refine ((Equiv.subRight t).hasSum_iff.mpr h).congr_fun fun x => ?_
  symm
  change w (x-t+u • t)*a (x-t) = _
  rw [show x-t+u • t = x+u • t-t by abel, ← ht (x-t), sub_add_cancel]

theorem band_period (ht : Period a t) (w : E → ℝ) (x : ℝ) :
    bandMass w a t (x+1) = bandMass w a t x := by
  unfold bandMass
  rw [← (Equiv.addRight t).tsum_eq (along w a t x)]
  refine tsum_congr fun y => ?_
  simp only [along, Equiv.coe_addRight, ht y, add_smul, one_smul]
  rw [show y + (x • t + t) = y + t + x • t by abel]

theorem band_pos (hs : Smooth w t b) (ha : Density w a) (u : ℝ) :
    0 ≤ bandMass w a t u := tsum_nonneg fun x => mul_nonneg (hs.pos _).le (ha.nn x)

theorem grid_flip (d : ℕ) [NeZero d] (f : ℝ → ℝ) (h : ∀ x, f (x+1) = f x) :
    gridMean d (fun u => f (1-u)) = gridMean d f := by
  refine Eq.trans ?_ (grid_period d f h)
  unfold gridMean
  congr 1
  rw [← Equiv.sum_comp Fin.revPerm (fun k : Fin d => f (mark k + 1/d))]
  refine sum_congr rfl fun k _ => congrArg f ?_
  have hd : (0:ℝ) < d := by exact_mod_cast NeZero.pos d
  simp only [mark, Fin.revPerm_apply, Fin.val_rev]
  rw [Nat.cast_sub (by omega)]
  push_cast
  field_simp
  ring

theorem band_lower (d : ℕ) [NeZero d] (hs : Smooth w t b) (ht : Period a t)
    (ha : Density w a) : b * massOf w a ≤ gridMean d (bandMass w a t) := by
  have h : ∀ u : ℝ, 0 ≤ u → u ≤ 1 →
      2*b*massOf w a ≤ bandMass w a t u + bandMass w a t (1-u) := by
    intro u hu hv
    refine hasSum_le (fun x => ?_) (ha.total.hasSum.mul_left (2*b))
      ((along_sum hs ht ha hu hv).add (reverse_along ht
        (along_sum hs ht ha (sub_nonneg.mpr hv) (sub_le_self _ hu))))
    simpa only [along,add_mul,mul_assoc] using
      mul_le_mul_of_nonneg_right (hs.center x u hu hv) (ha.nn x)
  have g := grid_mono d (f := fun _ => 2*b*massOf w a)
    (g := fun u => bandMass w a t u + bandMass w a t (1-u)) h
  rw [grid_const, show gridMean d (fun u => bandMass w a t u + bandMass w a t (1-u)) =
      gridMean d (bandMass w a t) + gridMean d (fun u => bandMass w a t (1-u)) by
        simp only [gridMean, sum_add_distrib, add_div],
    grid_flip d _ (band_period ht w)] at g
  linarith

end QXY.Ray
