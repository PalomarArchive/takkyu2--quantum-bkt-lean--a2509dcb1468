module

public import QXY.ExpectedCost
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Uniform positive probability for both current insertions, on every side length. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Dipole

open QXY.Ray

variable {n j : ℕ} {P : Stream n} {B : ℝ} {A : Law n}

theorem stop_level (n : ℕ) : ∃ j, ¬huge n j := by
  refine ⟨side n,fun h => ?_⟩
  have he := (Nat.lt_two_pow_self (n:=side n)).le
  have ht := he.trans (Nat.pow_le_pow_right (by decide : 0 < 2)
    (show side n ≤ 22+13*side n by omega))
  unfold huge horizon at h
  omega

def level (n : ℕ) := Nat.find (stop_level n)

theorem level_ok (n : ℕ) : roomFor n 0 (level n) := by
  intro i _ hi
  rw [zero_add] at hi
  exact not_not.mp (Nat.find_min (stop_level n) hi)

theorem final_price (n : ℕ) : (Fintype.card (Site n):ℝ)*price (level n) ≤ 1/8 := by
  have h : side n ≤ 2*horizon (level n) := le_of_not_gt (Nat.find_spec (stop_level n))
  have ht : ((side n ^ 2:ℕ):ℝ) ≤ 2^(48+26*level n) :=
    by exact_mod_cast (Nat.pow_le_pow_left (h.trans (Nat.le_succ _)) 2).trans (square_size _)
  rw [card_site]
  refine (mul_le_mul_of_nonneg_right ht (price_pos _).le).trans ?_
  rw [price,← div_eq_mul_inv,div_le_div_iff₀ (by positivity) (by positivity),one_mul,
    show (8:ℝ) = 2^3 by norm_num,← pow_add]
  exact pow_two_bound (by omega)

theorem expected_deficit (T : Trial P B) (ha : Tame A rare) (k j : ℕ) :
    walk (expanded A) j (fun H => completion n k j (H j)) -
      walk (expanded A) j (fun H => reserve T.weight B k j (H j)) ≤ 2*overhead j := by
  induction k generalizing j with
  | zero =>
    have he : completion n 0 j = reserve T.weight B 0 j := by
      funext X
      by_cases h : X = ∅ <;> simp [completion,reserve,bit,h]
    rw [he,sub_self]
    exact mul_nonneg (by norm_num) (oh_pos _).le
  | succ k ih =>
    have hi := ih (j+1)
    rw [walk_next,walk_next] at hi
    simp only [extend_new] at hi
    simp only [completion,reserve,Mean.sub]
    change walk (expanded A) j (fun H => nextMask j (H j) (completion n k (j+1))) -
      walk (expanded A) j (fun H => nextMask j (H j) (reserve T.weight B k (j+1))) ≤ _ at hi
    linarith [mean_charge T ha j,oh_split j,oh_pos (j+1)]

theorem expected_gain (T : Trial P B) (ha : Tame A rare) :
    5/8 ≤ A (gain T (level n)) := by
  have ht := expected_deficit T ha (level n) 0
  rw [walk_zero,walk_zero] at ht
  have hl := (probability_left ha (level n)).trans (final_price n)
  have hg : expanded A (reserve T.weight B (level n) 0) - 1/8 ≤ A (gain T (level n)) := by
    let E := roll (univ : Finset (Site n)).toList
    have h := A.mono (f:=fun X => E (fun F => reserve T.weight B (level n) 0 (X ∪ F)) - 1/8)
      (g:=gain T (level n)) (fun _ => le_max_right ..)
    rw [A.sub,A.const] at h
    exact h
  change A (success (level n)) - expanded A (reserve T.weight B (level n) 0) ≤ 2*overhead 0 at ht
  norm_num [overhead] at ht
  linarith

def prize (T : Trial P B) (X : Finset (Site n)) :=
  if 0 ∈ X ∨ T.point ∈ X then 0 else gain T (level n) X

theorem prize_le (T : Trial P B) (X : Finset (Site n)) :
    prize T X ≤ gain T (level n) X := by
  rw [prize]
  split
  · exact (gain_range ..).1
  exact le_rfl

theorem prize_nn (T : Trial P B) (X : Finset (Site n)) : 0 ≤ prize T X := by
  rw [prize]
  split
  · exact le_rfl
  exact (gain_range ..).1

theorem rare_site (ha : Tame A rare) (x : Site n) : A (fun X => bit (x ∈ X)) ≤ 1/16 := by
  have hu : rare ≤ 1/16 := by
    rw [rare,← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (le_trans (by norm_num : (16:ℝ) ≤ 2^4) (pow_two_bound (by decide)))
  simpa only [singleton_subset_iff,card_singleton,pow_one] using
    (ha {x}).trans (by rw [card_singleton,pow_one]; exact hu)

theorem expected_prize (T : Trial P B) (ha : Tame A rare) :
    1/2 ≤ A (prize T) := by
  have h := A.mono (f:=fun X => gain T (level n) X - bit (0 ∈ X) - bit (T.point ∈ X))
    (g:=prize T) (fun X => by
      have h := (gain_range T (level n) X).2
      rw [prize]
      split
      · next he =>
          rcases he with h₁|h₂
          · rw [bit_true h₁]
            linarith [bit_nn (T.point ∈ X)]
          rw [bit_true h₂]
          linarith [bit_nn ((0:Site n) ∈ X)]
      linarith [bit_nn (T.point ∈ X),bit_nn ((0:Site n) ∈ X)])
  rw [A.sub,A.sub] at h
  linarith [expected_gain T ha,rare_site ha 0,rare_site ha T.point]

end QXY.Dipole
