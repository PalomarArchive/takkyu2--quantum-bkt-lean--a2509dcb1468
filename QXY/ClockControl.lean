module

public import QXY.ClockBudget
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Accepted times keep both prefix discrepancies below sixteen after pairing. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Mosaic

open QXY.Ray QXY.Pulse Real

variable {a b c d k l n i j r s : ℕ} {x y z t h u v q : ℝ}
open QXY.Mark
variable {I : Type} [Fintype I] {p l₀ b₀ : ℕ} {w : Slot d} {u₀ : Event I}

def visibility (d k : ℕ) :=
  uniform (Times d k) (fun z => bit (timed (d := d) ⟨k,z⟩))

theorem free_mass (d : ℕ) (hk : k ≤ 16) : visibility d k = 1 := by
  have he (z : Times d k) : bit (timed (d := d) ⟨k,z⟩) = 1 := bit_true (early_open hk)
  rw [visibility,show (fun z : Times d k => bit (timed (d := d) ⟨k,z⟩)) =
    fun _ => 1 from funext he,Mean.const]

theorem visible (d k : ℕ) : timeShare k ≤ visibility d k := by
  rcases le_or_gt k 16 with hk|hk
  · rw [free_mass d hk,timeShare,ite_eq_left (by omega)]
    exact tiny_bounds.2
  rcases le_or_gt k 65 with hv|hv
  · have hh := guarded_mass hk hv d
    simp only [visibility,timed,ite_eq_left hv]
    refine le_trans ?_ hh
    unfold timeShare saving tinyLoss
    split_ifs <;> first | omega | norm_num
  simp only [timeShare,visibility,timed,ite_eq_right hv.not_ge,ite_eq_right (show ¬k ≤ 26 by omega)]
  exact aligned_budget (by omega) d

theorem guard_point (hw : Guarded w) (hk : 17 ≤ w.1) (hd : w.1 ≤ d)
    (hz : 0 ≤ z) (hp : p ≤ w.1) (b : Bool)
    (hb : ∀ j : ℕ, z < (j:ℝ)/centerCount w.1 →
      p ≤ visits (fence d (centerCount w.1) j b) w.2) :
    (p:ℝ) ≤ 16+centerCount w.1*z := by
  rcases le_or_gt p 16 with he|he
  · exact (show (p:ℝ) ≤ 16 by exact_mod_cast he).trans (le_add_of_nonneg_right (by positivity))
  let i := p-17
  have hi : i+17=p := by unfold i; omega
  have hn : i < w.1-16 := by omega
  have hv : 0 < centerCount w.1 := (center_spec hk hn).1
  have ht : ↑(i+1:ℕ)/(centerCount w.1:ℝ) ≤ z := by
    by_contra! hg
    exact (hw hd i hn b).not_ge ((le_of_eq hi).trans (hb _ hg))
  rw [div_le_iff₀ (by positivity)] at ht
  rw [← hi]
  push_cast at *
  linarith

theorem both_ends (a : I) (hw : timed w) (hk : 17 ≤ w.1)
    (ht : 0 ≤ u₀.time) (hu : u₀.time < 1) :
    (earlier a w u₀:ℝ) ≤ 16 + centerCount w.1*u₀.time ∧
    (w.1:ℝ) - earlier a w u₀ ≤ 16 + centerCount w.1*(1-u₀.time) := by
  rcases Classical.em (Aligned w) with ha|ha
  · have hs : (w.1:ℝ) ≤ centerCount w.1+15 := by
      exact_mod_cast (show w.1 ≤ centerCount w.1+15 by unfold centerCount; omega)
    constructor
    · linarith only [aligned_hi a ha ht,mul_le_mul_of_nonneg_right hs ht,hu]
    linarith only [aligned_lo a ha hu,mul_le_mul_of_nonneg_right hs (sub_nonneg.mpr hu.le),ht]
  have hd : w.1 ≤ d := le_of_not_gt fun h => ha (dense_aligned h)
  have hn : 0 < centerCount w.1 := by unfold centerCount; omega
  have hb : centerCount w.1 ≤ d := by unfold centerCount; omega
  unfold timed at hw
  split at hw
  · refine ⟨guard_point hw hk hd ht (earlier_le a w u₀) false
      (fun j hj => before_fence a hd hn hb hj),?_⟩
    rw [← Nat.cast_sub (earlier_le a w u₀)]
    exact guard_point hw hk hd (sub_nonneg.mpr hu.le) (Nat.sub_le ..) true
      fun j hj => after_fence a hd hn hb hj
  exact (ha hw).elim

end QXY.Mosaic
