module

public import QXY.BernoulliGrid
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Short intervals at the beginning and end of a slot pull back to explicit integer bands. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Mark

open QXY.Ray
variable {d k a j : ℕ} {s : Slot d}

variable {I : Type} [Fintype I] {u : Event I}

theorem stamp_index (hs : s.1 ≤ d) (hd : 7 ≤ d) {i : Fin s.1}
    (h : stamp s i < (j:ℝ)/7) : s.2 i ∈ band d j false := by
  apply mem_filter.mpr
  refine ⟨mem_univ _,?_⟩
  change (s.2 i).val < gateIndex d j
  have hp := NeZero.pos (ticks d)
  rw [stamp,ite_eq_left hs,div_lt_div_iff₀ (by positivity) (by norm_num)] at h
  have hv : 7*(s.2 i).val < j*ticks d := by
    rw [mul_comm]
    exact_mod_cast h
  rw [← index_eq hd j] at hv
  exact Nat.lt_of_mul_lt_mul_left hv

theorem reverse_index (hs : s.1 ≤ d) (hd : 7 ≤ d) {i : Fin s.1}
    (h : 1-stamp s i < (j:ℝ)/7) : s.2 i ∈ band d j true := by
  apply mem_filter.mpr
  refine ⟨mem_univ _,?_⟩
  change ticks d-gateIndex d j ≤ (s.2 i).val
  have hp := NeZero.pos (ticks d)
  have hi : (1-(j:ℝ)/7) < stamp s i := by linarith
  rw [stamp,ite_eq_left hs,lt_div_iff₀ (by positivity)] at hi
  have hv : 7*ticks d < j*ticks d + 7*(s.2 i).val := by
    exact_mod_cast (show (7:ℝ)*ticks d < j*ticks d + 7*(s.2 i).val from by linarith only [hi])
  rw [← index_eq hd j,← Nat.mul_add] at hv
  have := Nat.lt_of_mul_lt_mul_left hv
  omega

theorem before_band (a : I) (hs : s.1 ≤ d) (hd : 7 ≤ d) (h : u.time < (j:ℝ)/7) :
    earlier a s u ≤ visits (band d j false) s.2 :=
  card_le_card fun _ hv => mem_filter.mpr ⟨mem_univ _,
    stamp_index hs hd (lt_of_le_of_lt (time_mono (mem_filter.mp hv).2.le) h)⟩

theorem after_band (a : I) (hs : s.1 ≤ d) (hd : 7 ≤ d) (h : 1-u.time < (j:ℝ)/7) :
    s.1 - earlier a s u ≤ visits (band d j true) s.2 := by
  have he : (univ \ preceding a s u).card = s.1-earlier a s u := by
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,earlier]
  rw [← he]
  apply card_le_card
  intro i hi
  have hz := (mem_sdiff.mp hi).2
  have hv : u.time ≤ stamp s i :=
    time_mono (le_of_not_gt fun h' => hz (mem_filter.mpr ⟨mem_univ _,h'⟩))
  exact mem_filter.mpr ⟨mem_univ _,reverse_index hs hd (by linarith)⟩

end QXY.Mark
