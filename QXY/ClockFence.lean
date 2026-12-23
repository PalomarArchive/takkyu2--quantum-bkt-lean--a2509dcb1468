module

public import QXY.AlignedTime
public import QXY.BernoulliGrid
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Subintervals of length j over n and their prefix and suffix events. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Mosaic

open QXY.Ray QXY.Pulse Real

variable {a b c d k l n i j r s : ℕ} {x y z t h u v q : ℝ}
open QXY.Mark
variable {I : Type} [Fintype I] {p l₀ b₀ : ℕ} {w : Slot d} {u₀ : Event I}
def border (d n j : ℕ) := j*(ticks d/n)

theorem border_eq (hn : 0 < n) (hd : n ≤ d) (j : ℕ) : n*border d n j = j*ticks d := by
  rw [border,mul_left_comm,ticks,Nat.mul_div_cancel' (Nat.dvd_factorial hn hd)]

def fence (d n j : ℕ) (rev : Bool) :=
  univ.filter fun i : Fin (ticks d) => if rev then ticks d-border d n j ≤ i.val else i.val < border d n j

theorem fence_size (hd : n ≤ d) (hj : 1 ≤ j) (hu : j < n) (b : Bool) :
    n*(fence d n j b).card = j*ticks d := by
  have hn : 0 < n := by omega
  have h := border_eq hn hd j
  have hh := NeZero.pos (ticks d)
  have hl : 0 < border d n j := by
    have hp := Nat.mul_pos hj hh
    by_contra! ha
    rw [Nat.eq_zero_of_le_zero ha,mul_zero] at h
    omega
  have hu' : border d n j < ticks d := by
    exact Nat.lt_of_mul_lt_mul_left (h.trans_lt (Nat.mul_lt_mul_of_pos_right hu hh))
  cases b
  · have he : fence d n j false = Iio (⟨border d n j, hu'⟩ : Fin (ticks d)) := by
      ext; simp [fence,Fin.lt_def]
    rw [he,Fin.card_Iio]
    exact h
  have he : fence d n j true = Ici (⟨ticks d-border d n j,by omega⟩ : Fin (ticks d)) := by
    ext; simp [fence,Fin.le_def]
  rw [he,Fin.card_Ici]
  change n*(ticks d-(ticks d-border d n j)) = _
  rw [Nat.sub_sub_self hu'.le,h]

theorem stamp_test (hs : w.1 ≤ d) (hn : 0 < n) (hd : n ≤ d) {i : Fin w.1}
    (h : stamp w i < (j:ℝ)/n) : w.2 i ∈ fence d n j false := by
  apply mem_filter.mpr
  refine ⟨mem_univ _,?_⟩
  change (w.2 i).val < border d n j
  have hp := NeZero.pos (ticks d)
  rw [stamp,ite_eq_left hs,div_lt_div_iff₀ (by positivity) (by positivity)] at h
  have hv : n*(w.2 i).val < j*ticks d := by
    rw [mul_comm]
    exact_mod_cast h
  rw [← border_eq hn hd j] at hv
  exact Nat.lt_of_mul_lt_mul_left hv

theorem reverse_test (hs : w.1 ≤ d) (hn : 0 < n) (hd : n ≤ d) {i : Fin w.1}
    (h : 1-stamp w i < (j:ℝ)/n) : w.2 i ∈ fence d n j true := by
  apply mem_filter.mpr
  refine ⟨mem_univ _,?_⟩
  change ticks d-border d n j ≤ (w.2 i).val
  have hp := NeZero.pos (ticks d)
  have hi : (1-(j:ℝ)/n) < stamp w i := by linarith
  rw [stamp,ite_eq_left hs,lt_div_iff₀ (by positivity)] at hi
  field_simp at hi
  have hv : n*ticks d < j*ticks d + n*(w.2 i).val := by
    exact_mod_cast (show (n:ℝ)*ticks d < j*ticks d + n*(w.2 i).val from by linarith only [hi])
  rw [← border_eq hn hd j,← Nat.mul_add] at hv
  have := Nat.lt_of_mul_lt_mul_left hv
  omega

theorem before_fence (a : I) (hs : w.1 ≤ d) (hn : 0 < n) (hd : n ≤ d) (h : u₀.time < (j:ℝ)/n) :
    earlier a w u₀ ≤ visits (fence d n j false) w.2 :=
  card_le_card fun _ hv => mem_filter.mpr ⟨mem_univ _,
    stamp_test hs hn hd (lt_of_le_of_lt (time_mono (mem_filter.mp hv).2.le) h)⟩

theorem after_fence (a : I) (hs : w.1 ≤ d) (hn : 0 < n) (hd : n ≤ d) (h : 1-u₀.time < (j:ℝ)/n) :
    w.1 - earlier a w u₀ ≤ visits (fence d n j true) w.2 := by
  have he : (univ \ preceding a w u₀).card = w.1-earlier a w u₀ := by
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,earlier]
  rw [← he]
  apply card_le_card
  intro i hi
  have hz := (mem_sdiff.mp hi).2
  have hv : u₀.time ≤ stamp w i :=
    time_mono (le_of_not_gt fun h' => hz (mem_filter.mpr ⟨mem_univ _,h'⟩))
  exact mem_filter.mpr ⟨mem_univ _,reverse_test hs hn hd (by linarith)⟩

end QXY.Mosaic
