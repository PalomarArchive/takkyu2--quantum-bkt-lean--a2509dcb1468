module

public import QXY.BurstTail
public import QXY.Tile
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Reversal-invariant polar caps and the cost per marked site. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Ray

variable {m n : ℕ} {p : Settings} {r : ℝ}

def vol (n : ℕ) : ℝ := Fintype.card (Site n)

theorem vol_pos (n : ℕ) : 0 < vol n := by unfold vol; positivity

theorem cap_large (h : Large p m) : 1024*((p.T:ℝ)+1) ≤ cap m :=
  h.trans (mul_le_of_le_one_left (cap_pos _).le p.xi_le)

theorem cap_huge (h : Large p m) : 1024 ≤ cap m :=
  le_trans (by linarith [Nat.cast_nonneg (α := ℝ) p.T]) (cap_large h)

theorem strength (p : Settings) : 96 ≤ p.t :=
  p.broad.trans (mul_le_of_le_one_left p.positive.le (pow_le_one₀ soft_pos.le soft_le))

def quota (p : Settings) := Real.exp (-p.t/10)

theorem quota_pos (p : Settings) : 0 < quota p := Real.exp_pos _

theorem quota_lt (p : Settings) : quota p < tiny := by
  rw [quota,neg_div,Real.exp_neg,inv_lt_iff_one_lt_mul₀ (Real.exp_pos _)]
  have h : softness^2 ≤ tiny := by
    unfold softness tiny
    exact pow_le_pow_left₀ (by have := rare_pos; positivity) (by linarith [rare_pos]) _
  have hh := mul_le_mul_of_nonneg_right h p.positive.le
  have hg := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (p.t/10)) tiny_pos.le
  linarith [p.broad,tiny_pos]

def Far (j : Digit m) := 7/10*cap m ≤ |(j.val:ℝ)-spin m|
def AllFar (σ : State m n) := ∀ x, Far (σ x)

theorem far_rev (j : Digit m) : Far j.rev ↔ Far j := by
  have ht : ((j.rev.val:ℝ)) + (j.val:ℝ) + 1 = m+2 := by
    exact_mod_cast (show j.rev.val + j.val + 1 = m+2 by rw [Fin.val_rev]; omega)
  have he : (j.rev.val:ℝ)-spin m = -((j.val:ℝ)-spin m) := by unfold spin; linarith
  rw [Far,he,abs_neg,Far]

theorem far_of_out (hl : Large p m) {j : Digit m} (hj : ¬ Central m j.val) : Far j := by
  have hc := cap_huge hl
  have he : |spin m - cap m| = 1/2 := by
    rw [cap,show spin m - (spin m+1/2) = -(1/2:ℝ) by ring,abs_neg,abs_of_pos (by norm_num)]
  unfold Central at hj
  unfold Far
  linarith [abs_sub_le (j.val:ℝ) (spin m) (cap m)]

theorem far_amp (hl : Large p m) {j : Digit m} (hj : Far j)
    (h : |r - j.val| ≤ 8*(p.T:ℝ)+1) : amp m r ≤ 4/5 := by
  have hc := cap_pos m
  have ht : 3/5*cap m ≤ |r-cap m| := by
    have he : |cap m - spin m| = 1/2 := by
      rw [cap,add_sub_cancel_left,abs_of_pos (by norm_num)]
    unfold Far at hj
    rw [abs_sub_comm r (j.val:ℝ)] at h
    linarith [abs_sub_le (j.val:ℝ) r (spin m),abs_sub_le r (cap m) (spin m),cap_large hl,
      Nat.cast_nonneg (α := ℝ) p.T]
  rw [amp,div_le_iff₀ hc,Real.sqrt_le_iff]
  have he := pow_le_pow_left₀ (by positivity : 0 ≤ 3/5*cap m) ht 2
  rw [sq_abs] at he
  exact ⟨by positivity,by nlinarith⟩

end QXY.Ray
