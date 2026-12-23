module

public import QXY.ShellWard
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! A bound on both radii of a shell propagates through all larger radii.
The factor recording the number of crossed boxes is kept in the induction. -/

@[expose] public section
noncomputable section

open Classical

namespace QXY

variable {m n k j : ℕ} {c A B M h J β : ℝ}

def shellCost (m : ℕ) (c : ℝ) :=
  max 1 (max (2*cap m^2) (max (c*timeCost m c) (16*c*timeCost m c^2)))

theorem shell_ge (m : ℕ) (c : ℝ) : 1 ≤ shellCost m c := le_max_left ..

theorem shell_pos (m : ℕ) (c : ℝ) : 0 < shellCost m c :=
  lt_of_lt_of_le zero_lt_one (shell_ge ..)

theorem shell_pair_ge (m : ℕ) (c : ℝ) : 2*cap m^2 ≤ shellCost m c :=
  le_max_of_le_right (le_max_left ..)

theorem shell_current_ge (m : ℕ) (c : ℝ) : c*timeCost m c ≤ shellCost m c :=
  le_max_of_le_right (le_max_of_le_right (le_max_left ..))

theorem shell_step_ge (m : ℕ) (c : ℝ) : 16*c*timeCost m c^2 ≤ shellCost m c :=
  le_max_of_le_right (le_max_of_le_right (le_max_right ..))

def shellPrefactor (A : ℝ) := 1 / (64*A^3)

theorem shellPrefactor_pos (ha : 0 < A) : 0 < shellPrefactor A := by
  unfold shellPrefactor; positivity

theorem small_factor (ha : 1 ≤ A) (hh : 1 ≤ h) :
    let f := A*h*(shellPrefactor A/h^2)
    f ≤ 1/2 ∧ 2*A*h*(f*A) ≤ 1/32 := by
  have ha' : 0 < A := by linarith
  have hh' : 0 < h := by linarith
  dsimp [shellPrefactor]
  constructor
  · have ht : 1 ≤ A^2*h := one_le_mul_of_one_le_of_one_le (one_le_pow₀ ha) hh
    field_simp
    nlinarith
  field_simp
  norm_num

theorem far_enlarge (h : Far m n c k M) (he : M ≤ B) : Far m n c k B :=
  fun x hx => (h x hx).trans he

theorem iter_step (hc : 0 ≤ c) (hb : 0 ≤ B) (hm : 0 ≤ M)
    (hr : RimBound m n c k B) (hf : Far m n c (j*(k+1)) M) :
    Far m n c ((j+1)*(k+1)) (shellCost m c * (k+1:ℝ) * B * M) := by
  rw [Nat.succ_mul]
  refine far_enlarge (far_step hc hb hm hr hf) ?_
  gcongr
  exact shell_step_ge ..

theorem iter_bound (hc : 0 ≤ c)
    (hr : RimBound m n c k (shellPrefactor (shellCost m c)/(k+1:ℝ)^2))
    (hj : 1 ≤ j) :
    ∃ M : ℝ, 0 ≤ M ∧ Far m n c (j*(k+1)) M ∧
      ((j:ℝ)+1)*shellCost m c*(k+1:ℝ)*M ≤ 1/32 := by
  let A := shellCost m c
  let B := shellPrefactor A / (k+1:ℝ)^2
  let f := A*(k+1:ℝ)*B
  have ha := shell_pos m c
  have hb : 0 ≤ B := div_nonneg (shellPrefactor_pos ha).le (sq_nonneg _)
  have hp : 0 ≤ f := mul_nonneg (mul_nonneg ha.le (by positivity)) hb
  have hs := small_factor (shell_ge m c) (show (1:ℝ) ≤ k+1 by simp)
  induction j, hj using Nat.le_induction with
  | base =>
    have h₀ : Far m n c (0*(k+1)) A :=
      fun x _ => (equal_cap m c x).trans (shell_pair_ge m c)
    refine ⟨f*A,mul_nonneg hp ha.le,iter_step hc hb ha.le hr h₀,?_⟩
    rw [Nat.cast_one,one_add_one_eq_two]
    exact hs.2
  | succ j hj ih =>
    obtain ⟨M,hm,hf,he⟩ := ih
    refine ⟨f*M,mul_nonneg hp hm,iter_step hc hb hm hr hf,?_⟩
    rw [Nat.cast_succ]
    have hmul := mul_le_mul_of_nonneg_left (show f ≤ 1/2 from hs.1)
      (show 0 ≤ ((j:ℝ)+1+1)*shellCost m c*(k+1:ℝ)*M by positivity)
    have hle : 0 ≤ (j:ℝ)*shellCost m c*(k+1:ℝ)*M := by positivity
    linarith only [hmul,he,hle]

end QXY
