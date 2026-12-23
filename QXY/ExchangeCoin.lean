module

public import QXY.MarkGrid
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Refresh independent endpoint coins by permuting the finite sample space. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Mark

open QXY.Ray QXY.Rough
variable {m n d : ℕ} {x : Site n} {a : Arc n} {σ τ : State m n}

variable {s t : Frame n d}

variable {I : Type} [Fintype I]

def swapAt (i : I) : (I → Tint) × Tint ≃ (I → Tint) × Tint where
  toFun r := (Function.update r.1 i r.2, r.1 i)
  invFun r := (Function.update r.1 i r.2, r.1 i)
  left_inv r := by simp
  right_inv r := by simp

theorem refresh (i : I) (g : (I → Tint) → ℝ) :
    (∑ χ, (∑ k : Tint, g (Function.update χ i k))/4) = ∑ χ, g χ := by
  have h := (swapAt i).sum_comp (fun p => g p.1)
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at h
  simp only [swapAt,Equiv.coe_fn_mk,sum_const,card_univ,Fintype.card_prod,
    Fintype.card_bool,nsmul_eq_mul,← mul_sum,Tint] at h
  rw [← sum_div,h]
  push_cast
  ring

def coin (w : Moment n) (x : Site n) (g : Finset (Moment n) → ℝ)
    (A : Finset (Moment n)) :=
  if hit x w.2 then (g A + g (insert w A))/2 else g A

def keepMark (w : Moment n) (x : Site n) (A : Finset (Moment n)) (k : Tint) :=
  if markAt x w.2 k then insert w A else A

theorem average_pair (w : Moment n) (g : Site n → Finset (Moment n) → ℝ)
    (A : Site n → Finset (Moment n)) :
    (∑ k, ∏ x, g x (keepMark w x (A x) k))/4 =
    ∏ x, coin w x (g x) (A x) := by
  let y := src w.2
  let z := dst w.2
  have hne : z ≠ y := (src_ne_dst _).symm
  let D := (univ.erase y).erase z
  have peel (f : Site n → ℝ) : (∏ x, f x) = f y * (f z * ∏ x ∈ D, f x) := by
    rw [← mul_prod_erase _ _ (mem_univ y),← mul_prod_erase _ _
      (mem_erase.mpr ⟨hne,mem_univ z⟩)]
  have he (x) (hx : x ∈ D) : x ≠ y ∧ x ≠ z :=
    ⟨(mem_erase.mp (mem_erase.mp hx).2).1,(mem_erase.mp hx).1⟩
  have ht (k : Tint) : (∏ x ∈ D, g x (keepMark w x (A x) k)) = ∏ x ∈ D, g x (A x) := by
    exact prod_congr rfl fun x hx => by
      simp [keepMark,markAt,show x ≠ src w.2 from (he x hx).1,show x ≠ dst w.2 from (he x hx).2]
  have hh : (∏ x ∈ D, coin w x (g x) (A x)) = ∏ x ∈ D, g x (A x) := by
    exact prod_congr rfl fun x hx => by
      simp [coin,hit,show x ≠ src w.2 from (he x hx).1,show x ≠ dst w.2 from (he x hx).2]
  simp only [peel,ht,hh]
  rw [Fintype.sum_prod_type]
  simp [keepMark,markAt,coin,hit,y,z,src_ne_dst,(src_ne_dst w.2).symm]
  ring

end QXY.Mark
