module

public import QXY.ClockFence
public import QXY.ClockChernoff
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Allocate the time loss over both tails and every possible integer threshold. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Mosaic

open QXY.Ray QXY.Pulse Real

variable {a b c d k l n i j r s : ℕ} {x y z t h u v q : ℝ}
open QXY.Mark
variable {I : Type} [Fintype I] {p l₀ b₀ : ℕ} {w : Slot d} {u₀ : Event I}

def centerCount (k : ℕ) := k-(26-k)
def tilt (k : ℕ) := if k ≤ 26 then (23:ℕ) else 2
def saving (k : ℕ) := if k ≤ 26 then (100000000:ℕ) else 20
def divisor (k : ℕ) := (k-16)*2*saving k

def expense (k i : ℕ) : Bool :=
  let n := centerCount k
  let a := tilt k
  decide ((n+a*(i+1))^k * divisor k ≤ n^k*(a+1)^(i+17))

theorem bill_check : Cascade.scan (fun i => Cascade.scan (expense (17+i)) (i+1)) 49 = true := by
  decide +kernel

theorem saving_pos (k : ℕ) : 0 < saving k := by unfold saving; split <;> decide
theorem divisor_pos (hk : 17 ≤ k) : 0 < divisor k :=
  Nat.mul_pos (by omega) (saving_pos _)

theorem center_spec (hk : 17 ≤ k) (hi : i < k-16) :
    0 < centerCount k ∧ centerCount k ≤ k ∧ i+1 < centerCount k := by
  unfold centerCount; omega

theorem expense_ok (hk : 17 ≤ k) (hu : k ≤ 65) (hi : i < k-16) :
    (centerCount k + tilt k*(i+1))^k * divisor k ≤ (centerCount k)^k*(tilt k+1)^(i+17) := by
  obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le hk
  have h := Cascade.scan_spec bill_check (by omega : v < 49)
  exact of_decide_eq_true (Cascade.scan_spec h (by omega : i < v+1))

def failed (d k i : ℕ) (b : Bool) (z : Times d k) :=
  bit (¬visits (fence d (centerCount k) (i+1) b) z < i+17)

theorem miss (hk : 17 ≤ k) (hu : k ≤ 65) (hd : k ≤ d) (hi : i < k-16) (b : Bool) :
    uniform (Times d k) (failed d k i b) ≤ 1/(divisor k:ℝ) := by
  obtain ⟨hp,ht,he⟩ := center_spec hk hi
  refine (overload (tilt k) k (i+17) hp (fence_size (ht.trans hd) (by omega) he b)).trans ?_
  have := divisor_pos hk
  rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  exact_mod_cast expense_ok hk hu hi

end QXY.Mosaic
