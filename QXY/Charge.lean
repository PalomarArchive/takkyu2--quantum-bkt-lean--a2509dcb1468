module

public import QXY.Words
import Mathlib.Tactic.Abel

/-! Conservation laws tested against arbitrary additive site potentials. -/

@[expose] public section
noncomputable section

open Classical Matrix Finset

namespace QXY

variable {I E : Type} [AddCommGroup E] {v : I → E}
  {A B : Matrix I I ℝ} {p q : E}

def Shift (v : I → E) (A : Matrix I I ℝ) (p : E) : Prop :=
  ∀ i j, A i j ≠ 0 → v i - v j = p

theorem Shift.transpose (h : Shift v A p) : Shift v Aᵀ (-p) := by
  intro i j e
  rw [← h j i e, neg_sub]

theorem Shift.mul [Fintype I] (h : Shift v A p) (k : Shift v B q) :
    Shift v (A * B) (p+q) := by
  intro i j e
  rw [Matrix.mul_apply] at e
  obtain ⟨l, _, hl⟩ := exists_ne_zero_of_sum_ne_zero e
  obtain ⟨ha,hb⟩ := mul_ne_zero_iff.mp hl
  rw [← h i l ha, ← k l j hb, sub_add_sub_cancel]

theorem shift_one [DecidableEq I] (v : I → E) : Shift v (1 : Matrix I I ℝ) 0 := by
  intro i j h
  by_cases e : i = j
  · rw [e, sub_self]
  · exact False.elim (h (Matrix.one_apply_ne e))

theorem Shift.closed [Fintype I] (h : Shift v A p) (ht : A.trace ≠ 0) : p = 0 := by
  obtain ⟨i, _, hi⟩ := exists_ne_zero_of_sum_ne_zero ht
  rw [← h i i hi, sub_self]

variable {m n : ℕ}

def charge (f : Site n → E) (σ : State m n) : E := ∑ x, (σ x).val • f x

def gradient (f : Site n → E) (a : Arc n) : E := f (dst a) - f (src a)

def transfer (f : Site n → E) (u : List (Arc n)) : E := (u.map (gradient f)).sum

theorem raise_shift (m : ℕ) (f : Site n → E) (x : Site n) :
    Shift (charge f) (raise m x) (f x) := by
  intro σ τ h
  obtain ⟨hx,hy⟩ := raise_cond h
  rw [charge, charge, ← Finset.sum_sub_distrib, sum_eq_single_of_mem x (mem_univ _)]
  · rw [hx, add_smul, one_nsmul, add_sub_cancel_left]
  · intro y _ e
    rw [hy y e, sub_self]

theorem pair_shift (m : ℕ) (f : Site n → E) (x y : Site n) :
    Shift (charge f) (pair m x y) (f x - f y) := by
  rw [sub_eq_add_neg]
  exact (raise_shift m f x).mul (raise_shift m f y).transpose

theorem hop_shift (m : ℕ) (f : Site n → E) (a : Arc n) :
    Shift (charge f) (hop m a) (gradient f a) := pair_shift m f (dst a) (src a)

theorem chain_shift (m : ℕ) (f : Site n → E) (u : List (Arc n)) :
    Shift (charge f) (chain m u) (transfer f u) := by
  induction u with
  | nil => exact shift_one _
  | cons a _ h => exact (hop_shift m f a).mul h

theorem closed_transfer (f : Site n → E) {u : List (Arc n)} (h : (chain m u).trace ≠ 0) :
    transfer f u = 0 := (chain_shift m f u).closed h

theorem pair_transfer (f : Site n → E) {u : List (Arc n)} {x y : Site n}
    (h : (chain m u * pair m x y).trace ≠ 0) :
    transfer f u = f y - f x := by
  have e := ((chain_shift m f u).mul (pair_shift m f x y)).closed h
  rw [← neg_sub, ← sub_eq_add_neg] at e
  exact sub_eq_zero.mp e

theorem transfer_congr {f g : Site n → E} {u : List (Arc n)}
    (h : ∀ a ∈ u, gradient f a = gradient g a) : transfer f u = transfer g u := by
  rw [transfer, transfer, List.map_congr_left h]

theorem transfer_zero {f : Site n → E} {u : List (Arc n)}
    (h : ∀ a ∈ u, f (dst a) = f (src a)) : transfer f u = 0 := by
  induction u with
  | nil => rfl
  | cons a u ih =>
    change f (dst a) - f (src a) + transfer f u = 0
    rw [h a (by simp), sub_self, zero_add]
    exact ih (fun b hb => h b (by simp [hb]))

end QXY
