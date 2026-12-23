module

public import QXY.TraceBoard
public import QXY.CycleTrace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Use the reflection maximum for Hermitian matrix letters via realification. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Ray

open Matrix

variable {D : Type} [Fintype D] [DecidableEq D]

def doubleMat (A : Mat D ℂ) : Mat (D × Bool) ℝ :=
  Matrix.of fun i j => if i.2 = j.2 then (A i.1 j.1).re
    else if i.2 then (A i.1 j.1).im else -(A i.1 j.1).im

omit [Fintype D] in
theorem double_one : doubleMat (1 : Mat D ℂ) = 1 := by
  ext ⟨i,b⟩ ⟨j,d⟩
  cases b <;> cases d <;> by_cases h : i = j <;> simp [doubleMat,Matrix.one_apply,h]

omit [DecidableEq D] in
theorem double_mul (A B : Mat D ℂ) :
    doubleMat (A*B) = doubleMat A * doubleMat B := by
  ext ⟨i,b⟩ ⟨j,d⟩
  cases b <;> cases d <;>
    simp only [doubleMat,Matrix.of_apply,Matrix.mul_apply,Fintype.sum_prod_type,Fintype.sum_bool,
      Bool.false_eq_true,Bool.true_eq_false,ite_true,ite_false,Complex.re_sum,Complex.im_sum,
      Complex.mul_re,Complex.mul_im,← sum_neg_distrib] <;>
    refine sum_congr rfl fun _ _ => ?_ <;> ring

omit [Fintype D] [DecidableEq D] in
theorem double_star (A : Mat D ℂ) : (doubleMat A)ᵀ = doubleMat Aᴴ := by
  ext ⟨i,b⟩ ⟨j,d⟩
  cases b <;> cases d <;> simp [doubleMat]

omit [DecidableEq D] in
theorem double_trace (A : Mat D ℂ) : (doubleMat A).trace = 2 * A.trace.re := by
  rw [trace,trace,Fintype.sum_prod_type,Complex.re_sum,mul_sum]
  exact sum_congr rfl fun i _ => by simp [doubleMat,two_mul]

theorem double_pow (A : Mat D ℂ) (k : ℕ) : doubleMat (A^k) = doubleMat A ^ k := by
  induction k with
  | zero => rw [pow_zero,pow_zero,double_one]
  | succ k h => rw [pow_succ,pow_succ,double_mul,h]

variable {X : Type} [Fintype X]

theorem double_word (A : X → Mat D ℂ) (k : ℕ) (f : Fin k → X) :
    doubleMat (List.ofFn (A ∘ f)).prod ∈ Board.words (univ.image (doubleMat ∘ A)) k := by
  induction k with
  | zero => rw [List.ofFn_zero,List.prod_nil,double_one]; exact Board.zero
  | succ k ih =>
    rw [List.ofFn_succ,List.prod_cons,double_mul]
    exact Board.succ.mpr ⟨doubleMat (A (f 0)),mem_image.mpr ⟨f 0,mem_univ _,rfl⟩,
      _,ih (fun i => f i.succ),rfl⟩

theorem board_cycle {n : ℕ} (hn : Even (side n)) (A : X → Mat D ℂ)
    (ha : ∀ x, (A x).IsHermitian) (f : Coord n → X) :
    ∃ b : X, (cycleProd (A ∘ f)).trace.re ≤ ((A b)^side n).trace.re := by
  obtain ⟨l,hl⟩ := hn
  have hp : 0 < l := by unfold side at hl; omega
  let s := univ.image (doubleMat ∘ A)
  have hs : Board.Stable s := by
    intro a h
    obtain ⟨b,_,rfl⟩ := mem_image.mp h
    exact mem_image.mpr ⟨b,mem_univ _,by simp only [Function.comp_apply,double_star,(ha b).eq]⟩
  have h : doubleMat (cycleProd (A ∘ f)) ∈ Board.words s (l+l) := by
    rw [← hl]; exact double_word A (side n) (f ∘ zIndex n)
  obtain ⟨b,hb,hv⟩ := Board.maximum hs hp h
  obtain ⟨x,_,rfl⟩ := mem_image.mp hb
  simp only [Function.comp_apply,double_trace,double_star,(ha x).eq,← double_mul,
    ← double_pow] at hv
  rw [← sq,← pow_mul,two_mul l,← hl] at hv
  exact ⟨x,by linarith⟩

end QXY.Ray
