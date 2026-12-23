module

public import QXY.BernoulliGrid
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A single rational exponential tilt controls each of six extreme tails, uniformly in the mesh. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Mark

open QXY.Ray
variable {d k a j : ℕ} {s : Slot d}

def Runs (C : Finset (Fin (ticks d))) (v : Times d k) (j : ℕ) :=
  7*visits C v ≤ 301+(k-14)*(j-1)

set_option exponentiation.threshold 512 in
theorem sharp_tail {p : ℕ} (hk : 43 ≤ k) (hu : k ≤ 64) (hj : 1 ≤ j) (hr : j ≤ 3)
    (hp : 301+(k-14)*(j-1) ≤ 7*p) :
    1000000000000*(j+1)^k ≤ 8^p := by
  have h₁ : (1000000000000*(j+1)^64)^7 ≤ 8^(301+(64-14)*(j-1)) := by
    rcases (by omega : j=1 ∨ j=2 ∨ j=3) with rfl|rfl|rfl <;> decide
  have h₂ : 8^(j-1) ≤ ((j+1)^7) := by rcases (by omega : j=1 ∨ j=2 ∨ j=3) with rfl|rfl|rfl <;> decide
  apply le_of_pow_le_pow_left₀ (by decide : (7:ℕ) ≠ 0) (by positivity)
  rw [← pow_mul _ p,Nat.mul_comm p]
  refine le_trans ?_ (Nat.pow_le_pow_right (by decide) hp)
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 8^((64-k)*(j-1)) from by positivity)
  rw [← pow_add,add_assoc 301,← Nat.add_mul,show k-14+(64-k)=64-14 by omega]
  refine le_trans ?_ h₁
  rw [Nat.mul_comm (64-k),pow_mul _ (j-1)]
  refine le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h₂ _)) ?_
  rw [← pow_mul _ 7, Nat.mul_comm 7 _,pow_mul,← mul_pow,mul_assoc,← pow_add,
    show k+(64-k)=64 by omega]

theorem run_bound (hd : 7 ≤ d) (hk : 43 ≤ k) (hu : k ≤ 64) (hj : 1 ≤ j) (hr : j ≤ 3) (b : Bool) :
    uniform (Times d k) (fun v => bit (¬Runs (band d j b) v j)) ≤ 1/1000000000000 := by
  have h (v : Times d k) :
      ((1000000000000:ℝ)*(j+1:ℝ)^k)*bit (¬Runs (band d j b) v j) ≤ (8:ℝ)^visits (band d j b) v := by
    by_cases h : Runs (band d j b) v j
    · rw [bit_false (not_not.mpr h),mul_zero]
      positivity
    rw [bit_true h,mul_one]
    exact_mod_cast sharp_tail hk hu hj hr (lt_of_not_ge h).le
  have hg := (uniform (Times d k)).mono h
  rw [Mean.scale,visit_mgf _ (band_size hd hj hr b)] at hg
  have ht : 0 < ((j:ℝ)+1)^k := by positivity
  rw [mul_comm (1000000000000:ℝ),mul_assoc] at hg
  rw [le_div_iff₀ (by norm_num),mul_comm]
  exact le_of_mul_le_mul_left (hg.trans_eq (mul_one _).symm) ht

end QXY.Mark
