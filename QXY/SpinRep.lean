module

public import QXY.Replicas
public import QXY.SiteTensor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The two-copy action in the physical magnetization basis, with normalized spin ladders. -/

@[expose] public section
noncomputable section

open Classical Matrix Finset

namespace QXY

variable {m : ℕ}

def ladderC (m : ℕ) := (plus m).map Complex.ofReal

theorem ladderC_ne {i j : Digit m} (h : ladderC m i j ≠ 0) : i.val = j.val + 1 := by
  by_contra hn
  simp [ladderC,plus,hn] at h

theorem ladderC_sq {i j : Digit m} (h : i.val = j.val + 1) :
    ladderC m i j * ladderC m i j = (j.val + 1 : ℂ) * (m + 1 - j.val) := by
  have hn : 0 ≤ (m:ℝ)+1 - j.val := by
    apply sub_nonneg.mpr
    exact_mod_cast (show j.val ≤ m+1 by omega)
  rw [ladderC,Matrix.map_apply,plus,Matrix.of_apply,ite_eq_left h,
    ← Complex.ofReal_mul, ← sq, Real.sq_sqrt (by positivity)]
  push_cast
  rfl

theorem ladderC_pm (m : ℕ) :
    ladderC m * (ladderC m)ᵀ = diagonal (fun i => (i.val:ℂ) * (m + 2 - i.val)) := by
  ext i j
  rw [Matrix.mul_apply,diagonal_apply]
  simp only [transpose_apply]
  split
  · next e =>
    subst j
    by_cases hi : i.val = 0
    · simp only [hi,Nat.cast_zero,zero_mul]
      exact sum_eq_zero fun k _ => mul_eq_zero_of_left
        (by by_contra hn; have := ladderC_ne hn; omega) _
    let k : Digit m := ⟨i.val-1,by omega⟩
    have hk : i.val = k.val+1 := by unfold k; simp; omega
    rw [sum_eq_single_of_mem k (mem_univ _), ladderC_sq hk, hk]
    · push_cast; ring
    intro l _ hl
    exact mul_eq_zero_of_left (by by_contra hn; have := ladderC_ne hn; exact hl (Fin.ext (by omega))) _
  · next e =>
    refine sum_eq_zero fun k _ => ?_
    by_cases h : ladderC m i k = 0
    · rw [h, zero_mul]
    have g : ladderC m j k = 0 := by
      by_contra hn; exact e (Fin.ext ((ladderC_ne h).trans (ladderC_ne hn).symm))
    rw [g,mul_zero]

theorem ladderC_mp (m : ℕ) :
    (ladderC m)ᵀ * ladderC m = diagonal (fun i => ((i.val:ℂ)+1) * (m + 1 - i.val)) := by
  ext i j
  rw [Matrix.mul_apply,diagonal_apply]
  simp only [transpose_apply]
  split
  · next e =>
    subst j
    by_cases hi : i.val = m+1
    · simp only [hi,Nat.cast_add,Nat.cast_one,sub_self,mul_zero]
      exact sum_eq_zero fun k _ => mul_eq_zero_of_left
        (by by_contra hn; have := ladderC_ne hn; omega) _
    let k : Digit m := ⟨i.val+1,by omega⟩
    rw [sum_eq_single_of_mem k (mem_univ _)]
    · exact ladderC_sq rfl
    intro l _ hl
    exact mul_eq_zero_of_left (by by_contra hn; exact hl (Fin.ext (ladderC_ne hn))) _
  · next e =>
    refine sum_eq_zero fun k _ => ?_
    by_cases h : ladderC m k i = 0
    · rw [h, zero_mul]
    have g : ladderC m k j = 0 := by
      by_contra hn
      exact e (Fin.ext (Nat.add_right_cancel ((ladderC_ne h).symm.trans (ladderC_ne hn))))
    rw [g,mul_zero]

def spinOp (m : ℕ) : Gen → Mat (Digit m) ℂ
  | .up => ladderC m
  | .down => (ladderC m)ᵀ
  | .z => diagonal fun i => 2 * (i.val:ℂ) - ↑(m+1 : ℕ)

theorem spin_action (m : ℕ) : SingleAction (spinOp m) := by
  constructor
  · simp only [spinOp,ladderC_pm,ladderC_mp, diagonal_sub]
    apply diagonal_injective.eq_iff.mpr
    funext i
    push_cast
    ring
  · ext i j
    simp only [spinOp,Matrix.sub_apply,diagonal_mul,mul_diagonal,Matrix.smul_apply,smul_eq_mul]
    by_cases h : ladderC m i j = 0
    · simp [h]
    rw [ladderC_ne h]; push_cast; ring
  · ext i j
    simp only [spinOp,Matrix.sub_apply,diagonal_mul,mul_diagonal,Matrix.smul_apply,smul_eq_mul,
      transpose_apply]
    by_cases h : ladderC m j i = 0
    · simp [h]
    rw [ladderC_ne h]; push_cast; ring

def physical (m : ℕ) := replicated (spinOp m)

theorem physical_action (m : ℕ) : SpinAction (physical m) := (spin_action m).replicated

theorem physical_z (m : ℕ) (b : Bool) :
    physical m (b,.z) = diagonal (fun p : Grid (m+1) => wtGrid p b) := by
  rw [physical, replicated, spinOp, replica_diagonal]; rfl

end QXY
