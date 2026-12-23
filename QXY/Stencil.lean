module

public import QXY.ScreenError
public import QXY.FastReserve
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Time filtering for the rate-three clocks, preserving all counts through 42. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Mark

open QXY.Ray QXY.Rough QXY.Pulse

variable {d k : ℕ} {s : Slot d}

theorem reserve_cut (hk : 23 ≤ k) : premium (k+42) ≤ (k.factorial:ℝ)/(k:ℝ)^k := by
  have hp : 0 < (k:ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hx := Real.pow_div_factorial_le_exp _ hp.le k
  have hy : Real.exp (-(k:ℝ)) ≤ (k.factorial:ℝ)/(k:ℝ)^k := by
    rw [Real.exp_neg,inv_le_iff_one_le_mul₀ (Real.exp_pos _),
      mul_comm _ (Real.exp _),← mul_div_assoc,le_div_iff₀ (by positivity),one_mul]
    exact (div_le_iff₀ (by positivity)).mp hx
  refine le_trans ?_ hy
  rw [premium,penalty,Real.exp_le_exp,show k+42-48=k-6 by omega,
    Nat.cast_sub (by omega)]
  push_cast
  have hl : 23 ≤ (k:ℝ) := by exact_mod_cast hk
  nlinarith

def Checked (s : Slot d) := if 42 < s.1 ∧ s.1 ≤ 64 then Screen s else Loose s

def space (d k : ℕ) := uniform (Times d k) (fun v => bit (Checked (d := d) ⟨k,v⟩))

theorem space_mid (d : ℕ) (hk : 42 < k ∧ k ≤ 64) :
    space d k = roomMid d k := by simp [space,Checked,roomMid,hk]

theorem space_alt (d : ℕ) (hk : ¬(42 < k ∧ k ≤ 64)) :
    space d k = room d k := by simp [space,Checked,room,hk]

theorem share_room (d k : ℕ) : shareAt k ≤ space d k := by
  rw [shareAt]
  split
  next hk => rw [space_alt _ (by omega),room_small d hk]
  split
  · rw [space_mid _ (by omega)]
    exact (mul_le_of_le_one_right cushion_pos.le (penalty_le (by norm_num) _)).trans
      (screen_mass (by omega) (by omega) d)
  refine (mul_le_of_le_one_left (Real.exp_pos _).le cushion_le).trans ?_
  rw [space_alt _ (by omega)]
  obtain ⟨b,rfl⟩ := show ∃ b, k=b+42 from ⟨k-42,by omega⟩
  exact (reserve_cut (by omega)).trans (room_bound d (by omega))

theorem space_pos (d k : ℕ) : 0 < space d k :=
  (shareAt_pos k).trans_le (share_room d k)

def stencil (s : Slot d) := shareAt s.1 / space d s.1 * bit (Checked s)

theorem stencil_nn (s : Slot d) : 0 ≤ stencil s :=
  mul_nonneg (div_nonneg (shareAt_pos _).le (space_pos _ _).le) (bit_nn _)

theorem stencil_le (s : Slot d) : stencil s ≤ 1 :=
  (mul_le_of_le_one_left (bit_nn _) ((div_le_one (space_pos ..)).mpr (share_room d s.1))).trans
    (bit_le _)

theorem stencil_small (h : s.1 ≤ 42) : stencil s = 1 := by
  have hv : ¬(42 < s.1 ∧ s.1 ≤ 64) := by omega
  rw [stencil,Checked,ite_eq_right hv,bit_true (loose_small h),space_alt _ hv,
    room_small _ h,shareAt,ite_eq_left h,div_one,mul_one]

theorem stencil_active (h : stencil s ≠ 0) : Checked s := by
  by_contra he
  exact h (by rw [stencil,bit_false he,mul_zero])

theorem stencil_mean (d k : ℕ) :
    uniform (Times d k) (fun v => stencil (d := d) ⟨k,v⟩) = shareAt k := by
  simp only [stencil,Mean.scale]
  exact div_mul_cancel₀ _ (space_pos d k).ne'

def gated (s : Slot d) := clock 3 s * stencil s

theorem gated_weight (d : ℕ) : Weight (gated (d := d)) :=
  (clock_weight (by norm_num : (0:ℝ) ≤ 3) d).test stencil_nn stencil_le

theorem gated_count (d : ℕ) :
    Push (gated (d := d)) Sigma.fst allot := by
  apply push_clock
  intro k
  change (∑ v : Times d k, (poisson 3 k / (Fintype.card (Times d k):ℝ)) *
    stencil (d := d) ⟨k,v⟩) = _
  rw [← mul_sum,div_mul_eq_mul_div,mul_div_assoc,allot]
  exact congrArg (poisson 3 k * ·) (stencil_mean d k)

end QXY.Mark
