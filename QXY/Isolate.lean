module

public import QXY.Join
public import QXY.Cut
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Entrywise comparison after isolating finitely many spins. -/

@[expose] public section
noncomputable section

open Classical Matrix Finset NormedSpace

namespace QXY

variable {I : Type} [Fintype I] {A B C D : Mat I ℝ}

def EntryLE {I : Type} (A B : Mat I ℝ) := ∀ i j, A i j ≤ B i j

omit [Fintype I] in
theorem EntryLE.refl (A : Mat I ℝ) : EntryLE A A := fun _ _ => le_rfl

omit [Fintype I] in
theorem EntryLE.trans (h : EntryLE A B) (k : EntryLE B C) : EntryLE A C :=
  fun i j => (h i j).trans (k i j)

theorem EntryLE.mul (h : EntryLE A B) (k : EntryLE C D)
    (hb : PositiveEntries B) (hc : PositiveEntries C) : EntryLE (A*C) (B*D) := by
  intro i j
  rw [Matrix.mul_apply,Matrix.mul_apply]
  exact sum_le_sum fun x _ => mul_le_mul (h i x) (k x j) (hc x j) (hb i x)

theorem EntryLE.trace (h : EntryLE A B) : A.trace ≤ B.trace :=
  sum_le_sum fun i _ => h i i

theorem EntryLE.heat [DecidableEq I] (h : EntryLE A B)
    (ha : PositiveEntries A) (hb : PositiveEntries B) : EntryLE (exp A) (exp B) := by
  have ht (l : ℕ) : EntryLE (A^l) (B^l) := by
    induction l with
    | zero => rw [pow_zero,pow_zero]; exact EntryLE.refl _
    | succ l ih => rw [pow_succ,pow_succ]; exact ih.mul h (hb.pow _) ha
  intro i j
  exact hasSum_le (fun l => mul_le_mul_of_nonneg_left (ht l i j) (by positivity))
    (exp_entry_sum A i j) (exp_entry_sum B i j)

variable {m n : ℕ} {c d : ℝ}

def outside (m : ℕ) (P : Finset (Site n)) (c : ℝ) := gen m n (inside Pᶜ c)
def rest (m : ℕ) (P : Finset (Site n)) (c : ℝ) := exp (outside m P c)

theorem outside_nn (hc : 0 ≤ c) (m : ℕ) (P : Finset (Site n)) : PositiveEntries (outside m P c) :=
  gen_nn (inside_nn _ hc) m

theorem outside_le (hc : 0 ≤ c) (m : ℕ) (P : Finset (Site n)) :
    EntryLE (outside m P c) (kinetic m n c) := by
  intro i j
  rw [outside,kinetic,gen,gen,Matrix.sum_apply,Matrix.sum_apply]
  exact sum_le_sum fun a _ => mul_le_mul_of_nonneg_right (inside_le _ hc _) (hop_nn m a i j)

theorem rest_le (hc : 0 ≤ c) (m : ℕ) (P : Finset (Site n)) :
    EntryLE (rest m P c) (evol m n c) :=
  (outside_le hc m P).heat (outside_nn hc m P) (gen_nn (fun _ => hc) m)

theorem outside_eq (m : ℕ) (P : Finset (Site n)) (c : ℝ) : outside m P c = c • outside m P 1 := by
  rw [outside,outside,gen,gen,Finset.smul_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [smul_smul]
  simp [inside, mul_ite]

theorem rest_mul (m : ℕ) (P : Finset (Site n)) (c d : ℝ) :
    rest m P c * rest m P d = rest m P (c+d) := by
  rw [rest,rest,rest,outside_eq m P c,outside_eq m P d,outside_eq m P (c+d),add_smul]
  exact (Matrix.exp_add_of_commute _ _ (((Commute.refl _).smul_left _).smul_right _)).symm

theorem rest_cost (hc : 0 ≤ c) (m : ℕ) (P : Finset (Site n)) :
    part m n c ≤ Real.exp (8 * P.card * c * cap m ^ 2) * (rest m P c).trace := by
  simpa only [Z,heat_eq,mul_one] using! deletion_cost zero_le_one hc m P

theorem sx_supported {x : Site n} {P : Finset (Site n)} (m : ℕ) (hx : x ∈ P) :
    sx m x ∈ supportSpace (· ∈ P) (Digit m) ℝ := by
  rw [sx_slot]
  exact tensor_supported (here x _) (fun y hy => by simp [here,show y ≠ x by rintro rfl; exact hy hx])

theorem rest_comm {x : Site n} {P : Finset (Site n)} (m : ℕ) (c : ℝ) (hx : x ∈ P) :
    sx m x * rest m P c = rest m P c * sx m x :=
  (separate (fun y => by simp; tauto) (sx_supported m hx)
    (supported_exp (gen_supported Pᶜ m c))).1

end QXY
