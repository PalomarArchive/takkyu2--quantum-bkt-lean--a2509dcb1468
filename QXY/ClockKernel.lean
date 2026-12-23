module

public import QXY.Broad
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Gaussian thinning of each directed Poisson count and exact neighboring ratios. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Ray

def poisson (t : ℝ) (k : ℕ) := t^k / (k.factorial:ℝ)
def penalty (ε : ℝ) (k : ℕ) := Real.exp (-ε*(k:ℝ)^2)
def damp (t ε : ℝ) (k : ℕ) := poisson t k * penalty ε k

def onInt (w : ℕ → ℝ) (k : ℤ) : ℝ := if 0 ≤ k then w k.toNat else 0

@[simp] theorem onInt_nat (w : ℕ → ℝ) (k : ℕ) : onInt w k = w k := by simp [onInt]

theorem onInt_nonneg {w : ℕ → ℝ} (h : ∀ k, 0 ≤ w k) (j : ℤ) : 0 ≤ onInt w j := by
  unfold onInt
  split
  · exact h _
  exact le_rfl

theorem onInt_sum {w : ℕ → ℝ} {v : ℝ} (h : HasSum w v) : HasSum (onInt w) v := by
  have hi : Function.Injective (fun k : ℕ => (k:ℤ)) := Int.ofNat_injective
  refine (hi.hasSum_iff (f := onInt w) ?_).mp (h.congr_fun fun k => onInt_nat _ _)
  intro x hx
  exact ite_eq_right (fun he => hx ⟨x.toNat,by simp [he]⟩)

variable {t ε : ℝ}

theorem penalty_le (he : 0 ≤ ε) (k : ℕ) : penalty ε k ≤ 1 :=
  Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr he) (sq_nonneg _))

theorem damp_pos (ht : 0 < t) (ε : ℝ) (k : ℕ) : 0 < damp t ε k := by
  unfold damp penalty poisson
  positivity

theorem damp_law (ht : 0 < t) (he : 0 ≤ ε) : CountLaw (onInt (damp t ε)) := by
  have hw : Summable (damp t ε) := by
    refine Summable.of_nonneg_of_le (fun k => (damp_pos ht ε k).le) ?_
      (Real.summable_pow_div_factorial t)
    intro k
    exact mul_le_of_le_one_right (show 0 ≤ poisson t k by unfold poisson; positivity)
      (penalty_le he k)
  refine ⟨(onInt_sum hw.hasSum).summable,fun _ h => ite_eq_right (not_le.mpr h),?_⟩
  intro j hj
  rw [onInt,ite_eq_left hj]
  exact damp_pos ht _ _

theorem damp_step (t ε : ℝ) (k : ℕ) :
    ((k:ℝ)+1)*damp t ε (k+1) = t*Real.exp (-ε*(2*k+1))*damp t ε k := by
  unfold damp poisson penalty
  rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_add_one,pow_succ,show
    -ε*((k:ℝ)+1)^2 = -ε*(2*k+1) + -ε*(k:ℝ)^2 by ring,Real.exp_add]
  field_simp

theorem damp_ratio (t ε : ℝ) (k : ℕ) :
    ((k:ℝ)+2)*(damp t ε k * damp t ε (k+2)) =
      ((k:ℝ)+1)*Real.exp (-2*ε)*damp t ε (k+1)^2 := by
  have h := damp_step t ε (k+1)
  push_cast at h
  rw [show (k:ℝ)+1+1 = k+2 by ring,show -ε*(2*((k:ℝ)+1)+1) = -2*ε + -ε*(2*k+1)
    by ring,Real.exp_add] at h
  rw [mul_left_comm,h]
  calc
    _ = Real.exp (-2*ε) * (t*Real.exp (-ε*(2*k+1))*damp t ε k) * damp t ε (k+1) := by ring
    _ = _ := by rw [← damp_step]; ring

end QXY.Ray
