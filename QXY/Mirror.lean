module

public import QXY.Records
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Spin reversal at arbitrary spin and complex conjugation. -/

@[expose] public section
noncomputable section

open Classical Matrix Finset Equiv
open scoped ComplexConjugate

namespace QXY

def Mirror {D : Type} (e : Perm D) (A B : Mat D ℂ) : Prop := ∀ i j, A (e i) (e j) = conj (B i j)

variable {D X E : Type} {e : Perm D} {A B C F : Mat D ℂ}

theorem Mirror.one [DecidableEq D] (e : Perm D) : Mirror e 1 1 := by
  intro i j; simp [Matrix.one_apply]

theorem Mirror.zero (e : Perm D) : Mirror e 0 0 := by intro i j; simp

theorem Mirror.add (h : Mirror e A B) (g : Mirror e C F) : Mirror e (A+C) (B+F) := by
  intro i j; rw [Matrix.add_apply,Matrix.add_apply,h,g,map_add]

theorem Mirror.smul {c d : ℂ} (hc : c = conj d) (h : Mirror e A B) :
    Mirror e (c • A) (d • B) := by
  intro i j; simp only [Matrix.smul_apply,hc,h i j,map_mul,smul_eq_mul]

theorem Mirror.real (r : ℝ) (h : Mirror e A B) : Mirror e (r • A) (r • B) := by
  intro i j; simp [Matrix.smul_apply,Complex.real_smul,h i j]

theorem Mirror.mul [Fintype D] (h : Mirror e A B) (g : Mirror e C F) :
    Mirror e (A*C) (B*F) := by
  intro i j
  rw [Matrix.mul_apply,Matrix.mul_apply,map_sum]
  symm
  refine Fintype.sum_equiv e _ _ fun k => ?_
  rw [h,g,map_mul]

theorem Mirror.sum {a b : E → Mat D ℂ} {s : Finset E} (h : ∀ i ∈ s, Mirror e (a i) (b i)) :
    Mirror e (∑ i ∈ s, a i) (∑ i ∈ s, b i) := by
  intro i j
  rw [Matrix.sum_apply, Matrix.sum_apply,map_sum]
  exact sum_congr rfl fun l hl => h l hl _ _

theorem Mirror.product [Fintype D] [DecidableEq D] {k : ℕ} {a b : Fin k → Mat D ℂ}
    (h : ∀ i, Mirror e (a i) (b i)) :
    Mirror e (List.ofFn a).prod (List.ofFn b).prod := by
  induction k with
  | zero => simpa using one e
  | succ k ih =>
    rw [List.ofFn_succ,List.ofFn_succ,List.prod_cons,List.prod_cons]
    exact (h 0).mul (ih (fun i => h i.succ))

theorem Mirror.pow [Fintype D] [DecidableEq D] (h : Mirror e A B) (n : ℕ) :
    Mirror e (A^n) (B^n) := by
  induction n with
  | zero => rw [pow_zero,pow_zero]; exact one _
  | succ n ih => rw [pow_succ,pow_succ]; exact ih.mul h

theorem Mirror.trace [Fintype D] (h : Mirror e A B) : A.trace = conj B.trace := by
  simp only [Matrix.trace,diag_apply,map_sum]
  exact (Fintype.sum_equiv e _ _ (fun i => (h i i).symm)).symm

def reflectSpin (m : ℕ) (X : Type) : Perm (Spins m X) :=
  (Equiv.refl X).arrowCongr Fin.revPerm

theorem plus_rev {m : ℕ} (i j : Digit m) : plus m i.rev j.rev = plus m j i := by
  simp only [plus,Matrix.of_apply,Fin.val_rev]
  have h : m+2-(j.val+1) + (j.val+1) = m+2 := by omega
  have hs : m+2-(i.val+1) = m+2-(j.val+1)+1 ↔ j.val = i.val+1 := by omega
  simp only [hs]
  split
  · next he =>
    congr 1
    have hu : ((m+2-(j.val+1) : ℕ):ℝ) + i.val = m := by exact_mod_cast (by omega :
      m+2-(j.val+1) + i.val = m)
    linear_combination ((i.val:ℝ) - ((m+2-(j.val+1) : ℕ):ℝ)) * hu
  rfl

variable [Fintype X] [DecidableEq X]

theorem mirror_spin (m : ℕ) (x : X) (b : Bool) :
    Mirror (reflectSpin m X) (siteSpin m x b) (siteSpin m x (!b)) := by
  intro σ τ
  rw [siteSpin,siteSpin,slot_apply,slot_apply]
  have he (y : X) : reflectSpin m X σ y = reflectSpin m X τ y ↔ σ y = τ y :=
    Fin.revPerm.injective.eq_iff
  by_cases h : ∀ y, y ≠ x → σ y = τ y
  · rw [ite_eq_left (fun y hy => (he y).mpr (h y hy)),ite_eq_left h]
    have hs (a : Spins m X) : reflectSpin m X a x = (a x).rev := rfl
    cases b <;> simp [spinOp,branch,ladderC,hs,plus_rev]
  rw [ite_eq_right (fun e => h fun y hy => (he y).mp (e y hy)),ite_eq_right h,map_zero]

theorem mirror_network [Fintype E] (m : ℕ) (c : ℝ) (g : Net E X) {u : Tags E} (h : Paired u) :
    Mirror (reflectSpin m X) (network m c g u) (network m c g u) := by
  rw [network,install,Fintype.sum_prod_type]
  apply Mirror.smul (Complex.conj_ofReal _).symm
  apply Mirror.sum
  intro j _
  rw [Fintype.sum_bool]
  have he (b : Bool) : Mirror (reflectSpin m X) (u (j,b) • edgeOp m g (j,b))
      (u (j,!b) • edgeOp m g (j,!b)) := by
    apply Mirror.smul (by rw [h j (!b),Bool.not_not])
    exact (mirror_spin m _ _).mul (mirror_spin m _ _)
  conv => arg 3; rw [add_comm]
  exact (he true).add (he false)

end QXY
