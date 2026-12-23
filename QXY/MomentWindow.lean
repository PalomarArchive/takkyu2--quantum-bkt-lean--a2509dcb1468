module

public import QXY.ReadingLaw
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Intervals for each one- and two-letter moment, including diagonal entries. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Cascade

open QXY.Mark QXY.Ray QXY.Polar

variable {I : Type} {S T A B : Finset I} {i j : I} {w f g e d : I → ℝ} {b : I → I → ℝ}
    {m l : ℕ} {x y z : ℝ}
variable {M u r p a v D R : ℝ} {q φ ψ : Finset I → ℝ} {F : Mark.Field I}
  {t : I → ℝ} {k : I}

def lowWt (B : Finset I) (r : ℝ) (i : I) := if i ∈ B then 1 else r

theorem low_nonneg (B : Finset I) (hr : 0 ≤ r) (i : I) : 0 ≤ lowWt B r i := by
  rw [lowWt]; split <;> first | exact hr | norm_num

structure Window (S : Finset I) (d w f : I → ℝ) (b : I → I → ℝ) : Prop where
  nn : ∀ j ∈ S, 0 ≤ d j
  top : ∀ j ∈ S, d j ≤ 2
  ge : ∀ j ∈ S, 1 ≤ w j
  single : ∀ j ∈ S, d j ≤ f j ∧ f j ≤ w j
  ordered : ∀ j ∈ S, ∀ k ∈ S, j ≠ k → d j * f k ≤ b j k
  lift : ∀ j ∈ S, ∀ k ∈ S, b j k ≤ w j * f k
  repeatAt : ∀ j ∈ S, b j j = f j
  comm : ∀ j ∈ S, ∀ k ∈ S, b j k = b k j

namespace Reads
variable (h : Reads T q w r 1) (hw : ∀ j, 1 ≤ w j)
include h hw

theorem first (hj : j ∈ T ∪ B) :
    lowWt B r j ≤ oneAt T B q j ∧ oneAt T B q j ≤ w j := by
  rw [lowWt]
  by_cases hb : j ∈ B
  · rw [ite_eq_left hb,h.fixed hb]
    exact ⟨le_rfl,hw j⟩
  have ht := (mem_union.mp hj).resolve_right hb
  rw [ite_eq_right hb,one_open _ _ hb]
  simpa only [h.total,mul_one,insert_empty_eq] using And.intro (h.lo ∅ (empty_subset _) j ht (notMem_empty _))
    (h.high ∅ (empty_subset _) j ht (notMem_empty _))

theorem window (B : Finset I) (hr : 0 ≤ r) (hp : r ≤ 2) :
    Window (T ∪ B) (lowWt B r) w (oneAt T B q) (twoAt T B q) := by
  have hn (k : I) (hk : k ∈ T ∪ B) : 0 ≤ oneAt T B q k :=
    (low_nonneg _ hr _).trans (h.first hw hk).1
  refine ⟨fun j _ => low_nonneg _ hr j,?_,fun j _ => hw j,
    fun _ hj => h.first hw hj,?_,?_,fun _ _ => two_repeat ..,fun _ _ _ _ => two_swap ..⟩
  · intro j _
    rw [lowWt]; split <;> linarith
  · intro j hj k hk he
    by_cases ha : j ∈ B
    · rw [two_fixed _ _ ha,lowWt,ite_eq_left ha,one_mul]
    by_cases hb : k ∈ B
    · rw [two_swap,two_fixed _ _ hb,h.fixed hb,mul_one]
      exact (h.first hw hj).1
    rw [two_open _ _ ha hb,one_open _ _ hb,lowWt,ite_eq_right ha]
    exact h.lo _ (singleton_subset_iff.mpr ((mem_union.mp hk).resolve_right hb)) _
      ((mem_union.mp hj).resolve_right ha) (by simpa using he)
  intro j hj k hk
  by_cases ha : j ∈ B
  · rw [two_fixed _ _ ha]
    exact le_mul_of_one_le_left (hn _ hk) (hw _)
  by_cases hb : k ∈ B
  · rw [two_swap,two_fixed _ _ hb,h.fixed hb,mul_one]
    exact (h.first hw hj).2
  rw [two_open _ _ ha hb,one_open _ _ hb]
  exact h.le hw (singleton_subset_iff.mpr ((mem_union.mp hk).resolve_right hb))
    ((mem_union.mp hj).resolve_right ha)

end Reads

namespace Window
variable (h : Window S d w f b)
include h

theorem pos (hi : i ∈ S) : 0 ≤ f i := (h.nn _ hi).trans (h.single _ hi).1

theorem pair_pos (hi : i ∈ S) (hj : j ∈ S) : 0 ≤ b i j := by
  by_cases he : i = j
  · subst j; rw [h.repeatAt i hi]; exact h.pos hi
  exact (mul_nonneg (h.nn _ hi) (h.pos hj)).trans (h.ordered _ hi _ hj he)

theorem cap (hi : i ∈ S) (hj : j ∈ S) : b i j ≤ w i*w j :=
  (h.lift _ hi _ hj).trans (mul_le_mul_of_nonneg_left (h.single _ hj).2
    (zero_le_one.trans (h.ge _ hi)))

end Window

end QXY.Cascade
