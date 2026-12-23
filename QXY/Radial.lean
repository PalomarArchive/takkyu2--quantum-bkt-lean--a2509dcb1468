module

public import QXY.Gauge
public import QXY.Shell
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Truncated square shells give a finite-volume logarithmic field. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY

variable {n : ℕ}

def harmonicSum (d : ℕ) := ∑ k ∈ range d, (2 * (k : ℝ) + 1)⁻¹

theorem harmonic_nonneg (d : ℕ) : 0 ≤ harmonicSum d :=
  sum_nonneg fun _ _ => by positivity

theorem harmonic_succ (d : ℕ) : harmonicSum (d+1) =
    harmonicSum d + (2 * (d : ℝ) + 1)⁻¹ := sum_range_succ ..

theorem harmonic_log (d : ℕ) : Real.log (1 + (d : ℝ)) ≤ 2 * harmonicSum d := by
  induction d with
  | zero => simp [harmonicSum]
  | succ d ih =>
    rw [harmonic_succ, Nat.cast_succ, mul_add]
    have he := Real.log_le_sub_one_of_pos (show 0 < (1 + ((d : ℝ) + 1)) / (1 + d) by positivity)
    rw [Real.log_div (by positivity) (by positivity)] at he
    have h : (1 + ((d : ℝ) + 1)) / (1 + d) - 1 ≤ 2 * (2 * (d : ℝ) + 1)⁻¹ := by
      field_simp
      linarith
    linarith

def shellField (d : ℕ) (t : ℝ) (x : Site n) := t * harmonicSum (min d (R x))

theorem shell_height (t : ℝ) (x : Site n) :
    shellField (R x) t x - shellField (R x) t (0 : Site n) = t * harmonicSum (R x) := by
  simp [shellField, R_zero, harmonicSum]

theorem shell_step (d r : ℕ) (t : ℝ) :
    t * harmonicSum (min d (r+1)) - t * harmonicSum (min d r) =
      if r < d then t * (2 * (r : ℝ) + 1)⁻¹ else 0 := by
  split
  · next h => rw [min_eq_right h, min_eq_right h.le, harmonic_succ]; ring
  · next h => rw [min_eq_left (by omega), min_eq_left (by omega), sub_self]

theorem raw_step {d r s : ℕ} (t : ℝ) (h : r ≤ s) (h' : s ≤ r + 1) :
    (t * harmonicSum (min d s) - t * harmonicSum (min d r)) ^ 2 =
      ∑ k ∈ range d, if cuts k r s then (t * (2 * (k : ℝ) + 1)⁻¹)^2 else 0 := by
  rcases h.eq_or_lt with e|e
  · subst s
    have he (k : ℕ) : ¬ cuts k r r := by unfold cuts; omega
    simp [he]
  have he : s = r + 1 := by omega
  subst s
  have hc (k : ℕ) : cuts k r (r+1) ↔ k = r := by unfold cuts; omega
  simp only [shell_step, hc, sum_ite_eq', mem_range]
  split <;> simp

theorem shell_sq (d : ℕ) (t : ℝ) (a : Arc n) :
    gradient (shellField d t) a ^ 2 = ∑ k ∈ range d,
      if a ∈ boundary n k then (t * (2 * (k : ℝ) + 1)⁻¹)^2 else 0 := by
  simp only [boundary, mem_filter, mem_univ, true_and, gradient, shellField]
  rcases le_total (R (src a)) (R (dst a)) with h|h
  · exact raw_step t h (R_arc a)
  · rw [sub_sq_comm]
    have e : R (src a) ≤ R (dst a) + 1 := by simpa using R_arc (rev a)
    simp_rw [cut_swap _ (R (src a)) (R (dst a))]
    exact raw_step t h e

theorem raw_bound {d r s : ℕ} {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) (h : r ≤ s)
    (h' : s ≤ r + 1) :
    |t * harmonicSum (min d s) - t * harmonicSum (min d r)| ≤ 1 := by
  rcases h.eq_or_lt with e|e
  · rw [e, sub_self, abs_zero]; exact zero_le_one
  rw [show s = r + 1 by omega, shell_step]
  split
  · rw [abs_of_nonneg (by positivity)]
    exact (mul_le_of_le_one_right ht (inv_le_one_of_one_le₀ (by simp))).trans ht'
  · simp

theorem shell_bound (d : ℕ) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) (a : Arc n) :
    |gradient (shellField d t) a| ≤ 1 := by
  unfold gradient shellField
  rcases le_total (R (src a)) (R (dst a)) with h|h
  · exact raw_bound ht ht' h (R_arc a)
  · rw [abs_sub_comm]
    exact raw_bound ht ht' h (by simpa using R_arc (rev a))

theorem shell_energy (n d : ℕ) (t : ℝ) :
    energy (n := n) (shellField d t) ≤ 8 * t ^ 2 * harmonicSum d := by
  simp only [energy, shell_sq, harmonicSum, Finset.mul_sum]
  rw [sum_comm]
  refine sum_le_sum fun k _ => ?_
  rw [← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul]
  have hc : ((boundary n k).card : ℝ) ≤ 8 * (2 * k + 1 : ℝ) := by
    exact_mod_cast boundary_card n k
  refine (mul_le_mul_of_nonneg_right hc (sq_nonneg _)).trans_eq ?_
  field_simp

end QXY
