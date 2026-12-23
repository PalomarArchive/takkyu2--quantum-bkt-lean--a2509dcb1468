module

public import QXY.BoseModel
public import QXY.SiteTensor
public import QXY.Charge
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Local oscillator and number matrices with a movable ceiling. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Bose

open Matrix

variable {m n ν : ℕ}

def bo (m : ℕ) : LocalOp m := Matrix.of fun r s =>
  if r.val = s.val + 1 then Real.sqrt (r.val:ℝ) else 0

theorem create_tensor (m : ℕ) (x : Site n) : create m x = tensor (here x (bo m)) := by
  ext σ τ
  rw [tensor_here,create, Matrix.of_apply, bo, Matrix.of_apply]
  split_ifs <;> simp_all

theorem destroy_tensor (m : ℕ) (x : Site n) :
    (create m x)ᵀ = tensor (here x (bo m)ᵀ) := by
  rw [create_tensor,tensor_transpose]
  congr 1
  funext y
  by_cases h : y = x <;> simp [here,h]

def siteMove (m : ℕ) (x y u : Site n) :=
  here x (bo m) u * here y (bo m)ᵀ u

theorem move_tensor (m : ℕ) (x y : Site n) : move m x y = tensor (siteMove m x y) := by
  rw [move, create_tensor,destroy_tensor,tensor_mul]
  rfl

theorem move_supported {P : Site n → Prop} {x y : Site n}
    (m : ℕ) (hx : P x) (hy : P y) :
    move m x y ∈ supportSpace P (Digit m) ℝ := by
  rw [move_tensor]
  exact tensor_supported _ fun u hu => by simp [siteMove,here,show u ≠ x by rintro rfl; contradiction,
    show u ≠ y by rintro rfl; contradiction]

def oneWell (m ν : ℕ) : LocalOp m := diagonal (fun j => ((j.val:ℝ)-ν)^2)

theorem well_tensor (m ν : ℕ) (x : Site n) :
    well m ν x = tensor (here x (oneWell m ν)) := by
  ext σ τ
  rw [tensor_here,well,oneWell,diagonal_apply,diagonal_apply]
  by_cases h : σ = τ
  · simp [h]
  have k : σ x = τ x → ¬∀ y, y ≠ x → σ y = τ y := by
    intro he hg
    apply h
    funext y
    by_cases e : y = x
    · exact e.symm ▸ he
    exact hg _ e
  by_cases he : σ x = τ x
  · simp only [ite_eq_right (k he),ite_eq_right h,ite_eq_left he]
  simp [h,he]

theorem well_supported {P : Site n → Prop} {x : Site n} (m ν : ℕ) (hx : P x) :
    well m ν x ∈ supportSpace P (Digit m) ℝ := by
  rw [well_tensor]
  exact tensor_supported _ fun u hu => by simp [here,show u ≠ x by rintro rfl; contradiction]

theorem bo_number (m : ℕ) : bo m * (bo m)ᵀ = diagonal (fun j : Digit m => (j.val:ℝ)) := by
  ext r s
  rw [Matrix.mul_apply,diagonal_apply]
  by_cases h : r.val = 0
  · simp [bo,h]
  let t : Digit m := ⟨r.val-1,by have := r.isLt; omega⟩
  have ht : r.val = t.val + 1 := by simp only [t]; omega
  rw [sum_eq_single_of_mem t (mem_univ _) (fun u _ hu => by
    simp [bo,show r.val ≠ u.val + 1 by intro he; exact hu (Fin.ext (by omega))])]
  by_cases e : r = s
  · subst s
    simp only [bo,of_apply,transpose_apply,ite_eq_left ht,ite_true]
    rw [← sq,Real.sq_sqrt (by positivity)]
  simp [bo,e,show s.val ≠ t.val+1 by intro he; exact e (Fin.ext (ht.trans he.symm))]

theorem number (m : ℕ) (x : Site n) :
    move m x x = diagonal (fun σ : State m n => ((σ x).val:ℝ)) := by
  have h : siteMove m x x = here x (bo m * (bo m)ᵀ) := by
    funext y
    by_cases e : y = x <;> simp [siteMove,here,e]
  rw [move_tensor,h,bo_number]
  ext σ τ
  rw [tensor_here,diagonal_apply,diagonal_apply]
  by_cases h : σ = τ
  · simp [h]
  have k : σ x = τ x → ¬∀ y, y ≠ x → σ y = τ y := by
    intro he hg
    apply h
    funext y
    by_cases e : y = x
    · exact e.symm ▸ he
    exact hg _ e
  by_cases he : σ x = τ x
  · simp only [ite_eq_right (k he),ite_eq_right h,ite_eq_left he]
  simp [h,he]

variable {E : Type} [AddCommGroup E]

theorem create_shift (m : ℕ) (f : Site n → E) (x : Site n) :
    Shift (charge f) (create m x) (f x) := by
  intro σ τ h
  rw [create,Matrix.of_apply] at h
  split at h
  · next h' =>
    obtain ⟨hx,hy⟩ := h'
    rw [charge,charge,← Finset.sum_sub_distrib,sum_eq_single_of_mem x (mem_univ _)]
    · rw [hx,add_smul,one_nsmul,add_sub_cancel_left]
    · intro y _ e
      rw [hy y e,sub_self]
  contradiction

theorem move_shift (m : ℕ) (f : Site n → E) (x y : Site n) :
    Shift (charge f) (move m x y) (f x - f y) := by
  rw [sub_eq_add_neg]
  exact (create_shift m f x).mul (create_shift m f y).transpose

end QXY.Bose
