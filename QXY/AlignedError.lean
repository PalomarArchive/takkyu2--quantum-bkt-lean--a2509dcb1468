module

public import QXY.AlignedTime
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Permuting the event labels costs at most one unit of discrepancy. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Mosaic

open QXY.Ray QXY.Pulse Real

variable {a b c d k l n i j r s : ℕ} {x y z t h u v q : ℝ}
open QXY.Mark
variable {I : Type} [Fintype I] {p l₀ b₀ : ℕ} {w : Slot d} {u₀ : Event I}
theorem aligned_lo (a : I) (h : Aligned w) {u : Event I} (ht : u.time < 1) :
    ((w.1:ℕ):ℝ)*u.time ≤ (earlier a w u:ℝ) + 1 := by
  obtain ⟨p,h⟩ := h
  by_contra! he
  have hs : ((w.1:ℕ):ℝ)*u.time ≤ ((w.1:ℕ):ℝ) := mul_le_of_le_one_right (by positivity) ht.le
  have hm : earlier a w u < w.1 := by exact_mod_cast
    (show (earlier a w u:ℝ) < ((w.1:ℕ):ℝ) from by linarith)
  let m : Fin w.1 := ⟨earlier a w u,by omega⟩
  have hsub : (Iic m).image p ⊆ preceding a w u := by
    intro j hj
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    have hi' : (i.val:ℝ) ≤ earlier a w u := by
      exact_mod_cast (show i.val ≤ m.val from (show i ≤ m from mem_Iic.mp hi))
    apply mem_filter.mpr
    refine ⟨mem_univ _,time_strict ?_⟩
    change stamp w (p i) < u.time
    apply lt_of_mul_lt_mul_left _ (Nat.cast_nonneg (w.1))
    linarith [(h i).2]
  have hg := card_le_card hsub
  rw [card_image_of_injective _ p.injective,Fin.card_Iic] at hg
  exact Nat.not_succ_le_self _ hg

theorem aligned_hi (a : I) (h : Aligned w) {u : Event I} (ht : 0 ≤ u.time) :
    (earlier a w u:ℝ) ≤ ((w.1:ℕ):ℝ)*u.time + 1 := by
  obtain ⟨p,h⟩ := h
  by_contra! he
  have hp : 0 ≤ ((w.1:ℕ):ℝ)*u.time := by positivity
  have hh : 1 < earlier a w u := by exact_mod_cast
    (show (1:ℝ) < earlier a w u by linarith)
  let k := earlier a w u - 1
  have hl := earlier_le a w u
  have hv : k+1=earlier a w u := by unfold k; omega
  let m : Fin w.1 := ⟨k,by omega⟩
  have hsub : (preceding a w u).image p.symm ⊆ Iio m := by
    intro j hj
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    obtain ⟨i,rfl⟩ := p.surjective i
    rw [p.symm_apply_apply]
    have hi' : stamp w (p i) ≤ u.time := time_mono (mem_filter.mp hi).2.le
    apply mem_Iio.mpr
    change i.val < k
    rw [← hv,Nat.cast_add,Nat.cast_one] at he
    exact_mod_cast (show (i.val:ℝ) < k from by
      linarith [(h i).1,mul_le_mul_of_nonneg_left hi' (Nat.cast_nonneg w.1 (α := ℝ))])
  have hg := card_le_card hsub
  rw [card_image_of_injective _ p.symm.injective,Fin.card_Iio] at hg
  change earlier a w u ≤ k at hg
  omega

end QXY.Mosaic
