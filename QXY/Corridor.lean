module

public import QXY.SpinPath
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A prefix stays close to the interpolation of the two endpoint occupancies. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Ray

variable {m n d K T : ℕ} {x : Site n} {s : Script n d}

theorem jump_le (x : Site n) (a : Arc n) : |jump x a| ≤ 1 := by
  rw [jump,abs_le]
  constructor <;> linarith [bit_le (x = src a),bit_nn (x = src a),
    bit_le (x = dst a),bit_nn (x = dst a)]

theorem incident_abs (x : Site n) (w : Arc n → ℝ) {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ a, hit x a → |w a| ≤ b) : |∑ a, jump x a * w a| ≤ 8*b := by
  rw [← sum_subset (subset_univ (near x)) (fun a _ ha => by
    rw [jump_zero (mt mem_near.mpr ha),zero_mul])]
  refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum (g := fun _ => b) ?_).trans ?_)
  · intro a ha
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (jump_le ..)).trans (h a (mem_near.mp ha))
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast near_card x) hb

def Few (K : ℕ) (x : Site n) (s : Script n d) := ∀ a, hit x a → (s a).1 ≤ K
def Straight (T : ℕ) (x : Site n) (s : Script n d) := ∀ a, hit x a → Admitted T (s a)

theorem Few.delta_le (h : Few K x s) : |delta x s| ≤ 8*(K:ℝ) := by
  refine incident_abs x (fun a => counts s a) (by positivity) ?_
  intro a ha
  rw [Nat.abs_cast]
  exact_mod_cast h a ha

theorem Few.straight (h : Few K x s) (ht : K ≤ T) : Straight T x s :=
  fun a ha => .inl ((h a ha).trans ht)

theorem near_line (h : Straight T x s) {u : Event (Arc n)} (ht : 0 ≤ u.time)
    (hu : u.time < 1) : |before x s u - delta x s * u.time| ≤ 8*((T:ℝ)+1) := by
  rw [before,delta,sum_mul,← sum_sub_distrib]
  simp only [mul_assoc,← mul_sub]
  exact incident_abs x _ (by positivity) fun a ha => prefix_error a (h a ha) ht hu

theorem level_dist (h : Straight T x s) (hd : |delta x s| ≤ 8*(T:ℝ))
    (a : Arc n) (i : Fin (s a).1) (v : ℝ) :
    |v + before x s (toEvent s ⟨a,i⟩) + bit (x = src a) - v| ≤ 16*((T:ℝ)+1) := by
  let u := toEvent s ⟨a,i⟩
  have ht : 0 ≤ u.time := stamp_nn ..
  have hu : u.time < 1 := stamp_lt ..
  have hl : |delta x s * u.time| ≤ 8*(T:ℝ) := by
    rw [abs_mul,abs_of_nonneg ht]
    exact (mul_le_of_le_one_right (abs_nonneg _) hu.le).trans hd
  have hh := near_line h ht hu
  change |v + before x s u + bit (x = src a) - v| ≤ _
  rw [abs_le] at hh hl ⊢
  constructor <;> linarith [bit_le (x = src a),bit_nn (x = src a)]

end QXY.Ray
