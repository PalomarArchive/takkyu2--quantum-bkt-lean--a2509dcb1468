module

public import QXY.Stagger
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Asymmetric prefix bounds. The free tail costs only once per unoriented bond. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Mark

open QXY.Ray
variable {I : Type} [Fintype I] {d : ℕ} {s : Slot d}

theorem lined_lo (a : I) (h : Lined s) {u : Event I} (ht : u.time < 1) :
    ((s.1-42:ℕ):ℝ)*u.time ≤ (earlier a s u:ℝ) + 1 := by
  obtain ⟨p,h⟩ := h
  by_contra! he
  have hs : ((s.1-42:ℕ):ℝ)*u.time ≤ ((s.1-42:ℕ):ℝ) := mul_le_of_le_one_right (by positivity) ht.le
  have hm : earlier a s u < s.1-42 := by exact_mod_cast
    (show (earlier a s u:ℝ) < ((s.1-42:ℕ):ℝ) from by linarith)
  let m : Fin s.1 := ⟨earlier a s u,by omega⟩
  have hsub : (Iic m).image p ⊆ preceding a s u := by
    intro j hj
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    have hi' : (i.val:ℝ) ≤ earlier a s u := by
      exact_mod_cast (show i.val ≤ m.val from (show i ≤ m from mem_Iic.mp hi))
    apply mem_filter.mpr
    refine ⟨mem_univ _,time_strict ?_⟩
    change stamp s (p i) < u.time
    apply lt_of_mul_lt_mul_left _ (Nat.cast_nonneg (s.1-42))
    have hv : i.val ≤ m.val := (show i ≤ m from mem_Iic.mp hi)
    linarith [(h i (lt_of_le_of_lt hv hm)).2]
  have hg := card_le_card hsub
  rw [card_image_of_injective _ p.injective,Fin.card_Iic] at hg
  exact Nat.not_succ_le_self _ hg

theorem lined_hi (a : I) (h : Lined s) (hk : 42 ≤ s.1) {u : Event I} (ht : 0 ≤ u.time) :
    (earlier a s u:ℝ) ≤ ((s.1-42:ℕ):ℝ)*u.time + 43 := by
  obtain ⟨p,h⟩ := h
  by_contra! he
  have hp : 0 ≤ ((s.1-42:ℕ):ℝ)*u.time := by positivity
  have hh : 43 < earlier a s u := by exact_mod_cast
    (show (43:ℝ) < earlier a s u by linarith)
  let k := earlier a s u - 43
  have hl := earlier_le a s u
  have hv : k+43=earlier a s u := by unfold k; omega
  let m : Fin s.1 := ⟨k,by omega⟩
  let z : Fin s.1 := ⟨s.1-42,by omega⟩
  have hsub : (preceding a s u).image p.symm ⊆ Iio m ∪ Ici z := by
    intro j hj
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    obtain ⟨i,rfl⟩ := p.surjective i
    rw [p.symm_apply_apply]
    have hi' : stamp s (p i) ≤ u.time := time_mono (mem_filter.mp hi).2.le
    rcases le_or_gt z i with hzi|hzi
    · exact mem_union_right _ (mem_Ici.mpr hzi)
    apply mem_union_left
    apply mem_Iio.mpr
    change i.val < k
    rw [← hv,Nat.cast_add] at he
    norm_num only [Nat.cast_ofNat] at he
    exact_mod_cast (show (i.val:ℝ) < k from by
      linarith [(h i hzi).1,mul_le_mul_of_nonneg_left hi' (Nat.cast_nonneg (s.1-42) (α := ℝ))])
  have hg := (card_le_card hsub).trans (card_union_le _ _)
  rw [card_image_of_injective _ p.symm.injective,Fin.card_Iio,Fin.card_Ici] at hg
  change earlier a s u ≤ k+(s.1-(s.1-42)) at hg
  omega

theorem loose_error (a : I) (h : Loose s) {u : Event I} (ht : 0 ≤ u.time) (hu : u.time < 1) :
    -42*u.time-1 ≤ (earlier a s u:ℝ) - s.1*u.time ∧
    (earlier a s u:ℝ) - s.1*u.time ≤ 43-42*u.time := by
  rcases h with h|h
  · constructor <;> linarith [evenly_lo a h hu,evenly_hi a h ht]
  rcases le_total 42 s.1 with hk|hk
  · have hl := lined_lo a h hu
    have hr := lined_hi a h hk ht
    rw [Nat.cast_sub hk,Nat.cast_ofNat] at hl hr
    constructor <;> linarith
  have hv : (s.1:ℝ) ≤ 42 := by exact_mod_cast hk
  have he : (earlier a s u:ℝ) ≤ s.1 := by exact_mod_cast earlier_le a s u
  constructor <;> nlinarith [Nat.cast_nonneg (α := ℝ) (earlier a s u)]

end QXY.Mark
