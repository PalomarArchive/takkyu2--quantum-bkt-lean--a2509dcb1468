module

public import QXY.StarVectors
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A discrete ground state transform for the centered first correction. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Rings

open QXY.Ray

variable {m h r n : ℕ} {x y u v : Plane} {z a b : ℝ}
variable {f g : Plane → ℝ} {L w : ℝ}

variable {U : Plane → ℕ} {f : Plane → ℝ}

theorem scale_max (x : Plane) : scaleAt x ≤ 100 := by
  unfold scaleAt
  split_ifs <;> decide

theorem link_nn (x y : Plane) : 0 ≤ (link x y:ℝ) := by
  unfold link
  push_cast
  apply sub_nonneg.mpr
  have hx : (scaleAt x:ℝ) ≤ 100 := by exact_mod_cast scale_max x
  have hy : (scaleAt y:ℝ) ≤ 100 := by exact_mod_cast scale_max y
  exact le_trans (b:=(173:ℝ)^2 * 100 * 100) (by gcongr; norm_num) (by norm_num)

def tint (f : Plane → ℝ) (x : Plane) := 173*(scaleAt x:ℝ)*f x/20000

def allot (U : Plane → ℕ) (f : Plane → ℝ) (x y : Plane) :=
  ((link x x:ℝ) * U x - (link x y:ℝ) * U y) * ((f x)^2/U x)

theorem pair_charge {s t X Y : ℝ}
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hx : s = 0 → X = 0) (hy : t = 0 → Y = 0) :
    2*X*Y ≤ t*(X^2/s) + s*(Y^2/t) := by
  rcases hs.eq_or_lt with he|he
  · simp [← he,hx he.symm]
  rcases ht.eq_or_lt with hh|hh
  · simp [← hh,hy hh.symm]
  field_simp
  linarith only [sq_nonneg (t*X-s*Y)]

theorem allot_cost (hx : U x = 0 → f x = 0) (hy : U y = 0 → f y = 0) :
    allot U f x y + allot U f y x ≤
      20000^2 * ((f x-f y)^2 - (tint f x-tint f y)^2) := by
  have he (x) (h : U x = 0 → f x = 0) : (U x:ℝ)*((f x)^2/U x) = (f x)^2 := by
    by_cases ht : U x = 0
    · simp [h ht]
    exact mul_div_cancel₀ _ (by exact_mod_cast ht)
  have hm := mul_le_mul_of_nonneg_left (pair_charge (Nat.cast_nonneg (U x))
    (Nat.cast_nonneg (U y)) (fun e => hx (by exact_mod_cast e))
    (fun e => hy (by exact_mod_cast e))) (link_nn x y)
  have hh : link y x = link x y := by unfold link; ring
  rw [allot,allot,hh,sub_mul,sub_mul,mul_assoc (link x x:ℝ),mul_assoc (link y y:ℝ),
    he _ hx,he _ hy]
  unfold link tint at *
  push_cast at hm ⊢
  linarith only [hm]

theorem allot_sum (h : ValidAt U x) : 0 ≤ ∑ y ∈ star 3 x, allot U f x y := by
  simp only [allot,← sum_mul]
  rcases (U x).eq_zero_or_pos with he|he
  · simp [he]
  exact mul_nonneg (by exact_mod_cast h he) (by positivity)

theorem star_factor (h : ∀ x ∈ tile 3, ValidAt U x ∧ (U x = 0 → f x = 0)) :
    series (edges 3) (tint f) ≤ series (edges 3) f := by
  have ht : 0 ≤ ∑ x ∈ tile 3, ∑ y ∈ star 3 x, allot U f x y :=
    sum_nonneg fun x hx => allot_sum (h x hx).1
  rw [← star_sum] at ht
  have hc := ht.trans (sum_le_sum fun e he => allot_cost
    (h e.1 (in_tile.mpr (in_edges.mp he).2)).2
    (h e.2 (in_tile.mpr ((in_edges.mp he).1.lower.trans (in_edges.mp he).2))).2)
  rw [← mul_sum,sum_sub_distrib] at hc
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hc (by norm_num))

end QXY.Rings
