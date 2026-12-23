module

public import QXY.Model
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Finite random shifts on a one-periodic orbit. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Ray

variable {d : ℕ} [NeZero d] {X : Type}

def mark (k : Fin d) : ℝ := (k.val:ℝ) / d

omit [NeZero d] in
theorem mark_nn (k : Fin d) : 0 ≤ mark k := by unfold mark; positivity

theorem mark_le (k : Fin d) : mark k ≤ 1 := by
  have hd : (0:ℝ) < d := by exact_mod_cast NeZero.pos d
  rw [mark, div_le_iff₀ hd, one_mul]
  exact_mod_cast k.isLt.le

def gridMean (d : ℕ) (f : ℝ → ℝ) : ℝ := (∑ k : Fin d, f (mark k)) / d

theorem grid_const (d : ℕ) [NeZero d] (a : ℝ) : gridMean d (fun _ => a) = a := by
  simp [gridMean, mul_div_cancel_left₀, NeZero.ne d]

theorem grid_sub (d : ℕ) (f g : ℝ → ℝ) :
    gridMean d (fun u => f u - g u) = gridMean d f - gridMean d g := by
  rw [gridMean, sum_sub_distrib, sub_div]
  rfl

theorem grid_mul (d : ℕ) (a : ℝ) (f : ℝ → ℝ) :
    gridMean d (fun u => a * f u) = a * gridMean d f := by
  rw [gridMean, ← mul_sum, mul_div_assoc]
  rfl

theorem grid_mono (d : ℕ) [NeZero d] {f g : ℝ → ℝ}
    (h : ∀ u, 0 ≤ u → u ≤ 1 → f u ≤ g u) : gridMean d f ≤ gridMean d g :=
  div_le_div_of_nonneg_right (sum_le_sum fun k _ => h _ (mark_nn k) (mark_le k))
    (Nat.cast_nonneg _)

theorem grid_nonneg (d : ℕ) [NeZero d] {f : ℝ → ℝ}
    (h : ∀ u, 0 ≤ u → u ≤ 1 → 0 ≤ f u) : 0 ≤ gridMean d f :=
  (grid_const d 0).symm.le.trans (grid_mono d h)

theorem grid_sum (d : ℕ) [NeZero d] {f : ℝ → X → ℝ} {g : ℝ → ℝ}
    (h : ∀ u, 0 ≤ u → u ≤ 1 → HasSum (f u) (g u)) :
    HasSum (fun x => gridMean d (fun u => f u x)) (gridMean d g) :=
  (hasSum_sum (s := univ) (f := fun k : Fin d => f (mark k))
    (a := fun k => g (mark k)) fun k _ => h _ (mark_nn k) (mark_le k)).div_const _

theorem grid_period (d : ℕ) [NeZero d] (f : ℝ → ℝ) (h : ∀ x, f (x+1) = f x) :
    gridMean d (fun u => f (u + 1/d)) = gridMean d f := by
  unfold gridMean
  congr 1
  rw [← Equiv.sum_comp (Equiv.addRight (1:Fin d)) (fun k => f (mark k))]
  refine sum_congr rfl fun k _ => ?_
  change f (mark k + 1/d) = f (mark (k+1))
  have hd : (0:ℝ) < d := by exact_mod_cast NeZero.pos d
  obtain _|d := d
  · exact Fin.elim0 k
  rw [mark, ← add_div, mark, Fin.val_add_one]
  split
  · next ht =>
      have he : k.val+1 = d+1 := by rw [ht]; rfl
      rw [← Nat.cast_add_one,he,div_self hd.ne',Nat.cast_zero, zero_div]
      simpa only [zero_add] using h 0
  rw [Nat.cast_add_one k.val]

theorem grid_rotate (d : ℕ) [NeZero d] (f : ℝ → ℝ) (h : ∀ x, f (x+1) = f x)
    (k : ℤ) : gridMean d (fun u => f (u + k/d)) = gridMean d f := by
  induction k using Int.induction_on with
  | zero => simp
  | succ n ih =>
    have h₁ := grid_period d (fun u => f (u+(n:ℝ)/d))
      (by intro x; convert h (x+(n:ℝ)/d) using 2; ring)
    push_cast at ih ⊢
    refine Eq.trans ?_ (h₁.trans ih)
    congr 1
    funext x
    congr 1
    ring
  | pred n ih =>
    have h₁ := grid_period d (fun u => f (u + ((-(n:ℤ)-1:ℤ):ℝ)/d))
      (by intro x; convert h (x+((-(n:ℤ)-1:ℤ):ℝ)/d) using 2; ring)
    refine h₁.symm.trans (Eq.trans ?_ ih)
    congr 1
    funext x
    congr 1
    push_cast
    ring

end QXY.Ray
