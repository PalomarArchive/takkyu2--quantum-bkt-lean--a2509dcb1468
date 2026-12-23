module

public import QXY.Release
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! Positive branches with exactly conserved total weight. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Ray

variable {E : Type} [AddCommGroup E] [Module ℝ E] {w a : E → ℝ} {t : E}
  {b c : ℝ} {d : ℕ} [NeZero d]

def freed (d : ℕ) (t : E) (c : ℝ) (a : E → ℝ) (x : E) :=
  c * gridMean d (fun u => a (x-u • t))

def slack (w : E → ℝ) (t : E) (c : ℝ) (x : E) (u : ℝ) :=
  ((1-u)*w x + u*w (x+t) - c*w (x+u • t)) / w x

def held (d : ℕ) (w : E → ℝ) (t : E) (c : ℝ) (a : E → ℝ) (x : E) :=
  gridMean d (slack w t c x) * a x

theorem freed_sum (d : ℕ) [NeZero d] (hs : Smooth w t b) (ht : Period a t)
    (ha : Density w a) (c : ℝ) :
    HasSum (fun x => w x * freed d t c a x) (c * gridMean d (bandMass w a t)) := by
  have h : ∀ u : ℝ, 0 ≤ u → u ≤ 1 →
      HasSum (fun x => w x * a (x-u • t)) (bandMass w a t u) := by
    intro u hu hv
    refine ((Equiv.subRight (u • t)).hasSum_iff.mpr
      (along_sum hs ht ha hu hv)).congr_fun fun x => ?_
    change _ = w (x-u • t+u • t) * a (x-u • t)
    rw [sub_add_cancel]
  refine ((grid_sum d (f := fun u x => w x * a (x-u • t)) h).mul_left c).congr_fun fun x => ?_
  rw [freed, grid_mul, mul_left_comm]

theorem held_sum (d : ℕ) [NeZero d] (hs : Smooth w t b) (ht : Period a t)
    (ha : Density w a) (c : ℝ) :
    HasSum (fun x => w x * held d w t c a x)
      (massOf w a - c * gridMean d (bandMass w a t)) := by
  have h : ∀ u : ℝ, 0 ≤ u → u ≤ 1 →
      HasSum (fun x => w x * (slack w t c x u * a x)) (massOf w a - c * bandMass w a t u) := by
    intro u hu hv
    refine ((affine_sum ht ha u).sub ((along_sum hs ht ha hu hv).mul_left c)).congr_fun
      fun x => ?_
    rw [← mul_assoc,slack,mul_div_cancel₀ _ (hs.pos x).ne',sub_mul,along,mul_assoc c]
  have hh := grid_sum d (f := fun u x => w x * (slack w t c x u * a x))
    (g := fun u => massOf w a - c * bandMass w a t u) h
  rw [grid_sub d (fun _ => massOf w a),grid_const,grid_mul] at hh
  refine hh.congr_fun fun x => ?_
  rw [held,grid_mul]
  simp only [gridMean,← sum_mul,div_mul_eq_mul_div]

theorem freed_density (d : ℕ) [NeZero d] (hs : Smooth w t b) (ht : Period a t)
    (ha : Density w a) (hc : 0 ≤ c) : Density w (freed d t c a) :=
  ⟨fun _ => mul_nonneg hc (grid_nonneg d fun _ _ _ => ha.nn _),
   (freed_sum d hs ht ha c).summable⟩

theorem held_density (d : ℕ) [NeZero d] (hs : Smooth w t b) (ht : Period a t)
    (ha : Density w a) (hc : c ≤ b) : Density w (held d w t c a) := by
  refine ⟨fun x => mul_nonneg (grid_nonneg d ?_) (ha.nn x), (held_sum d hs ht ha c).summable⟩
  intro u hu hv
  refine div_nonneg (sub_nonneg.mpr ?_) (hs.pos x).le
  exact (mul_le_mul_of_nonneg_right hc (hs.pos _).le).trans (hs.edge x u hu hv)

theorem freed_period (ht : Period a t) (d : ℕ) [NeZero d] (c : ℝ) (s : E)
    (k : ℤ) (h : Period a (s - ((k:ℝ)/d) • t)) : Period (freed d t c a) s := by
  intro x
  unfold freed
  congr 1
  have hp : ∀ u : ℝ, a (x-(u+1) • t) = a (x-u • t) := by
    intro u
    rw [← ht (x-(u+1) • t), add_smul, one_smul, sub_add_eq_sub_sub, sub_add_cancel]
  refine Eq.trans ?_ (grid_rotate d (fun u => a (x-u • t)) hp (-k))
  congr 1
  funext u
  symm
  rw [← h (x-(u+↑(-k:ℤ)/d) • t),Int.cast_neg,neg_div,add_smul,neg_smul]
  congr 1
  abel

theorem held_period (d : ℕ) (hw : ∀ x, 0 < w x) (c : ℝ) {s : E}
    (h : Period a s)
    (hs : ∀ x (u : ℝ), w (x+s+u • t) * w x = w (x+u • t) * w (x+s)) :
    Period (held d w t c a) s := by
  intro x
  rw [held,held,h]
  congr 2
  funext u
  have h1 := hs x 1
  rw [one_smul] at h1
  rw [slack,slack,div_eq_div_iff (hw _).ne' (hw _).ne']
  linear_combination u * h1 - c * hs x u

end QXY.Ray
