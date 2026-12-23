module

public import QXY.Thin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Deterministic control of prefixes, including events at identical grid times. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Ray

variable {I : Type} [Fintype I] {d T : ℕ} {s : Slot d}

def preceding (a : I) (s : Slot d) (u : Event I) :=
  univ.filter (fun i : Fin s.1 => Event.mk (stamp s i) a i.val < u)

def earlier (a : I) (s : Slot d) (u : Event I) := (preceding a s u).card

theorem earlier_le (a : I) (s : Slot d) (u : Event I) : earlier a s u ≤ s.1 := by
  simpa [earlier] using card_le_univ (preceding a s u)

theorem evenly_lo (a : I) (h : Evenly s) {u : Event I} (ht : u.time < 1) :
    (s.1:ℝ)*u.time ≤ (earlier a s u:ℝ) + 1 := by
  by_contra! he
  have hs : (s.1:ℝ)*u.time ≤ s.1 := mul_le_of_le_one_right (by positivity) ht.le
  have hm : earlier a s u < s.1 := by exact_mod_cast
    (show (earlier a s u:ℝ) < s.1 from by linarith)
  let m : Fin s.1 := ⟨earlier a s u,hm⟩
  have hsub : Iic m ⊆ preceding a s u := by
    intro i hi
    have hi' : (i.val:ℝ) ≤ earlier a s u := by
      exact_mod_cast (show i.val ≤ m.val from (show i ≤ m from mem_Iic.mp hi))
    apply mem_filter.mpr
    refine ⟨mem_univ _,time_strict ?_⟩
    change stamp s i < u.time
    apply lt_of_mul_lt_mul_left _ (Nat.cast_nonneg s.1)
    linarith [(h i).2]
  have hg := card_le_card hsub
  rw [Fin.card_Iic] at hg
  exact Nat.not_succ_le_self _ hg

theorem evenly_hi (a : I) (h : Evenly s) {u : Event I} (ht : 0 ≤ u.time) :
    (earlier a s u:ℝ) ≤ (s.1:ℝ)*u.time + 1 := by
  by_contra! he
  have hp : 0 ≤ (s.1:ℝ)*u.time := by positivity
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero
    (show earlier a s u ≠ 0 from by intro hz; rw [hz,Nat.cast_zero] at he; linarith)
  let m : Fin s.1 := ⟨k,by have := earlier_le a s u; omega⟩
  have hsub : preceding a s u ⊆ Iio m := by
    intro i hi
    have hi' : stamp s i ≤ u.time := time_mono (mem_filter.mp hi).2.le
    apply mem_Iio.mpr
    change i.val < k
    rw [hk,Nat.cast_succ] at he
    exact_mod_cast (show (i.val:ℝ) < k from by
      linarith [(h i).1,mul_le_mul_of_nonneg_left hi' (Nat.cast_nonneg s.1 (α := ℝ))])
  have hg := card_le_card hsub
  rw [Fin.card_Iio] at hg
  change earlier a s u ≤ k at hg
  omega

theorem prefix_error (a : I) (h : Admitted T s) {u : Event I}
    (ht : 0 ≤ u.time) (hu : u.time < 1) :
    |(earlier a s u:ℝ) - s.1*u.time| ≤ (T:ℝ)+1 := by
  rcases h with h|h
  · have h₁ : (earlier a s u:ℝ) ≤ T := by exact_mod_cast (earlier_le a s u).trans h
    have h₂ : (s.1:ℝ)*u.time ≤ T := (mul_le_of_le_one_right
      (Nat.cast_nonneg _) hu.le).trans (by exact_mod_cast h)
    exact abs_sub_le_iff.mpr ⟨by linarith [show 0 ≤ (s.1:ℝ)*u.time by positivity],
      by linarith [Nat.cast_nonneg (α := ℝ) (earlier a s u)]⟩
  rw [abs_le]
  constructor <;> linarith [evenly_lo a h hu,evenly_hi a h ht,Nat.cast_nonneg (α := ℝ) T]

end QXY.Ray
