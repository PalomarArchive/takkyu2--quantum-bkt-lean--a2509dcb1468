module

public import QXY.SquarePivot
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A normalized kernel and the diagonal correction when the sampled letters coincide. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Cascade

open QXY.Mark QXY.Ray QXY.Polar

variable {I : Type} {S T A B : Finset I} {i j : I} {w f g e d : I → ℝ} {b : I → I → ℝ}
    {m l : ℕ} {x y z : ℝ}

structure Pattern (S : Finset I) (b : I → I → ℝ) (e : I → ℝ) : Prop where
  unit : ∀ i ∈ S, e i ^ 2 = 1
  bounded : ∀ i ∈ S, ∀ j ∈ S, |b i j| ≤ 1
  diag : ∀ i ∈ S, b i i = 0
  off : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → b i j*b j i = -(e i*e j)
  three : ∀ i ∈ S, ∀ j ∈ S, ∀ k ∈ S,
    b i j*b i k + b j i*b j k + b k i*b k j ≤ 1

variable {F : Mark.Field I} {t : I → ℝ}

theorem unit_clock (h : Chronology F S t e) : Pattern S (fun i j => F.a i j / F.h) e := by
  have hp := h.hp
  refine ⟨fun i hi => ?_,fun i _ j _ => ?_,fun i _ => ?_,fun i hi j hj he => ?_,
    fun i hi j hj k hk => ?_⟩
  · rcases h.signs.all i hi with h'|h' <;> rw [h'] <;> norm_num
  · rw [abs_div,abs_of_pos hp,div_le_one hp]
    exact F.abs ..
  · rw [F.zero,zero_div]
  · rcases lt_or_gt_of_ne (fun hx => he (h.ht hi hj hx) : t i ≠ t j) with ht|ht
    · rw [(h.early _ hj _ hi ht).1,(h.early _ hj _ hi ht).2]
      field_simp
    rw [(h.early _ hi _ hj ht).1,(h.early _ hi _ hj ht).2]
    field_simp
  have hz := h.ordered i hi j hj k hk
  simp only [div_mul_div_comm,← add_div,← sq,div_le_one (pow_pos hp 2)]
  exact hz

theorem diagonal_room (hx : 0 ≤ x) (ha : 0 ≤ y) (hy : x+y ≤ 1) (m : ℕ) :
    x^(m+1)+(m+1:ℝ)*y*x^m ≤ 1 := by
  induction m with
  | zero => simpa using hy
  | succ m ih =>
    rw [Nat.cast_succ,pow_succ _ (m+1),pow_succ _ m]
    rw [pow_succ] at ih
    have hv := pow_nonneg hx m
    linarith only [ih,mul_nonneg (mul_nonneg hv hx) (show 0 ≤ 1-(x+y) by linarith),
      mul_nonneg (mul_nonneg (mul_nonneg (show (0:ℝ)≤m+1 by positivity) ha) hv)
        (show 0 ≤ 1-x by linarith)]

namespace Pattern

variable (h : Pattern S b e) (p : ChanceVec S w)
include h p

theorem room (hi : i ∈ S) : dot S w (b i) (b i)+w i ≤ 1 := by
  rw [dot,avg,← add_sum_erase S (fun j => w j*(b i j*b i j)) hi,h.diag i hi]
  rw [← p.sum,← add_sum_erase S w hi]
  simp only [mul_zero,zero_add]
  rw [add_comm]
  refine add_le_add le_rfl (sum_le_sum fun j hj => ?_)
  have hm := (mem_erase.mp hj).2
  exact mul_le_of_le_one_right (p.nn j hm)
    (by rw [← sq,← sq_abs]; exact pow_le_one₀ (abs_nonneg _) (h.bounded _ hi _ hm))

theorem product_abs (hi : i ∈ S) (hj : j ∈ S) : |dot S w (b i) (b j)| ≤ 1 := by
  refine p.abs fun k hk => ?_
  rw [abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (h.bounded _ hi _ hk)).trans (h.bounded _ hj _ hk)

end Pattern

end QXY.Cascade
