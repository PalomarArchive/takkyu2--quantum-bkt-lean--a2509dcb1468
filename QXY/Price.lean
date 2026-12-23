module

public import QXY.RollMoment
public import QXY.Islands
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Geometric bounds for one failed group or two earlier surviving marks. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Ray

def price (j : ℕ) : ℝ := (2^(512+128*j):ℝ)⁻¹

theorem price_pos (j : ℕ) : 0 < price j := by unfold price; positivity

theorem price_zero : rare+rare ≤ price 0 := by
  unfold rare price
  simp only [mul_zero,add_zero]
  rw [← two_mul,← div_eq_mul_inv,← one_div,div_le_div_iff₀ (by positivity) (by positivity),one_mul,
    ← pow_succ']
  exact pow_le_pow_right₀ (by norm_num) (by decide)

theorem pow_two_bound {a b : ℕ} (h : a ≤ b) : (2:ℝ)^a ≤ 2^b :=
  pow_le_pow_right₀ (by norm_num) h

theorem one_price (j : ℕ) : rare*price j ≤ price (j+1)/2 := by
  unfold price rare
  rw [← mul_inv,div_eq_mul_inv,← mul_inv]
  apply (inv_le_inv₀ (by positivity) (by positivity)).mpr
  rw [← pow_add,← pow_succ]
  exact pow_two_bound (by omega)

theorem square_size (j : ℕ) : (2*horizon j + 1 : ℕ)^2 ≤ 2^(48+26*j) := by
  have h : 2*horizon j + 1 ≤ 2^(24+13*j) := by
    unfold horizon
    rw [show 24+13*j = 2+(22+13*j) by omega,pow_add 2 2]
    have hp : 0 < 2^(22+13*j) := by positivity
    omega
  refine (Nat.pow_le_pow_left h 2).trans_eq ?_
  rw [← pow_mul,show (24+13*j)*2 = 48+26*j by omega]

theorem two_price {j a : ℕ} (ha : a ≤ (2*horizon j+1)^2) :
    (a:ℝ)*price (lag j)^2 ≤ price (j+1)/2 := by
  have hb : (a:ℝ) ≤ 2^(48+26*j) := by exact_mod_cast ha.trans (square_size j)
  refine (mul_le_mul_of_nonneg_right hb (sq_nonneg _)).trans ?_
  unfold price
  rw [inv_pow,div_eq_mul_inv,← mul_inv,← div_eq_mul_inv,← one_div]
  rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  rw [← pow_mul,← pow_succ,← pow_add]
  exact pow_two_bound (by unfold lag; omega)

theorem price_step {j a : ℕ} (ha : a ≤ (2*horizon j+1)^2) :
    rare*price j + (a:ℝ)*price (lag j)^2 ≤ price (j+1) := by
  linarith [one_price j,two_price ha]

def sample (k : ℕ) : ℕ := 2^(30+13*k) - 4

theorem sample_size (k : ℕ) : side (sample k) = 2^(30+13*k) := by
  apply Nat.sub_add_cancel
  exact Nat.pow_le_pow_right (n := 2) (by decide) (by omega : 2 ≤ 30+13*k)

theorem sample_huge (k : ℕ) : huge (sample k) k := by
  unfold huge horizon
  rw [sample_size,← pow_succ']
  exact Nat.pow_lt_pow_right (by decide) (by omega)

theorem total_price (k : ℕ) :
    (Fintype.card (Site (sample k)):ℝ)*price k ≤ 1/2 := by
  rw [card_site,sample_size,price,← div_eq_mul_inv,div_le_div_iff₀ (by positivity)
    (by positivity),one_mul]
  push_cast
  rw [← pow_mul,← pow_succ]
  exact pow_two_bound (by omega)

end QXY.Ray
