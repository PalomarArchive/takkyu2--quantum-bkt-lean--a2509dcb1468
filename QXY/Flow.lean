module

public import QXY.Records
import Mathlib.Tactic.Abel

/-! Selection rules on each transfer slice. -/

@[expose] public section
noncomputable section

open Classical Matrix Finset

namespace QXY

variable {D X I : Type} {f : D → ℤ} {A B : Mat D ℂ} {r s : ℤ}

def Carries (f : D → ℤ) (A : Mat D ℂ) (r : ℤ) : Prop :=
  ∀ i j, A i j ≠ 0 → f i - f j = r

theorem Carries.zero (f : D → ℤ) (r : ℤ) : Carries f 0 r := fun _ _ h => (h rfl).elim

theorem Carries.one [DecidableEq D] (f : D → ℤ) : Carries f 1 0 := by
  intro i j h
  by_cases e : i = j
  · rw [e,sub_self]
  exact (h (Matrix.one_apply_ne e)).elim

theorem Carries.add (ha : Carries f A r) (hb : Carries f B r) : Carries f (A+B) r := by
  intro i j h
  by_cases e : A i j = 0
  · exact hb i j (fun g => h (by rw [Matrix.add_apply,e,g,add_zero]))
  exact ha i j e

theorem Carries.smul {K : Type} [SMulZeroClass K ℂ] (c : K) (h : Carries f A r) :
    Carries f (c • A) r := by
  exact fun i j he => h i j (fun e => he (by rw [Matrix.smul_apply,e,smul_zero]))

theorem Carries.sum {M : I → Mat D ℂ} {u : Finset I} (h : ∀ i ∈ u, Carries f (M i) r) :
    Carries f (∑ i ∈ u, M i) r := by
  intro i j he
  rw [Matrix.sum_apply] at he
  obtain ⟨a,ha,hg⟩ := exists_ne_zero_of_sum_ne_zero he
  exact h a ha i j hg

theorem Carries.mul [Fintype D] (ha : Carries f A r) (hb : Carries f B s) :
    Carries f (A*B) (r+s) := by
  intro i j he
  rw [Matrix.mul_apply] at he
  obtain ⟨l,_,h⟩ := exists_ne_zero_of_sum_ne_zero he
  obtain ⟨a,b⟩ := mul_ne_zero_iff.mp h
  rw [← ha i l a,← hb l j b,sub_add_sub_cancel]

theorem Carries.product [Fintype D] [DecidableEq D] {a : I → Mat D ℂ} {u : I → ℤ}
    (h : ∀ i, Carries f (a i) (u i)) (w : List I) :
    Carries f (w.map a).prod (w.map u).sum := by
  induction w with
  | nil => exact one _
  | cons i w ih => exact (h i).mul ih

theorem Carries.ofFn [Fintype D] [DecidableEq D] {k : ℕ} {a : Fin k → Mat D ℂ} {u : Fin k → ℤ}
    (h : ∀ i, Carries f (a i) (u i)) :
    Carries f (List.ofFn a).prod (∑ i, u i) := by
  simpa only [List.map_ofFn,Function.comp_id,List.sum_ofFn] using
    product h (List.ofFn (id : Fin k → Fin k))

theorem Carries.closed [Fintype D] (h : Carries f A r) (ht : A.trace ≠ 0) : r = 0 := by
  obtain ⟨i,_,hi⟩ := exists_ne_zero_of_sum_ne_zero ht
  rw [← h i i hi,sub_self]

variable [Fintype X] [DecidableEq X] {m n p k : ℕ}

def totalSpin (σ : Spins m X) : ℤ := ∑ x, (σ x).val

theorem signStep_not (b : Bool) : signStep (!b) = -signStep b := by
  cases b <;> simp [signStep]

theorem carries_spin (m : ℕ) (x : X) (b : Bool) :
    Carries totalSpin (siteSpin m x b) (signStep b) := by
  intro σ τ h
  rw [siteSpin,slot_apply] at h
  split at h
  · next he =>
    rw [totalSpin,totalSpin,← sum_sub_distrib, sum_eq_single_of_mem x (mem_univ _)]
    · cases b
      · have := ladderC_ne (i := σ x) (j := τ x) h
        unfold signStep; simp; omega
      · have := ladderC_ne (i := τ x) (j := σ x) h
        unfold signStep; simp; omega
    exact fun y _ hy => by rw [he y hy,sub_self]
  exact (h rfl).elim

theorem carries_network [Fintype I] (m : ℕ) (c : ℝ) (g : Net I X) (u : Tags I) :
    Carries totalSpin (network m c g u) 0 := by
  apply Carries.smul
  apply Carries.sum
  intro a _
  apply Carries.smul
  rw [edgeOp,← show signStep a.2 + signStep (!a.2) = 0 by rw [signStep_not,add_neg_cancel]]
  exact (carries_spin _ _ _).mul (carries_spin _ _ _)

theorem gate_carries (m : ℕ) (a b : Mark p) :
    Carries totalSpin (gate (leftOp m) (rightOp m) a b) (signal a - signal b) := by
  cases a <;> cases b
  · simp only [signal,sub_self,gate]; exact .one _
  · next v =>
    rw [signal,signal,zero_sub,← signStep_not]
    exact carries_spin m v.1 (!v.2)
  · next v =>
    rw [signal,signal,sub_zero]
    exact carries_spin m v.1 v.2
  exact .zero _ _

theorem tick_carries (m k : ℕ) (c v : ℝ) (a b : Mark p) :
    Carries totalSpin (tickMap m p k c v a b) (signal a - signal b) := by
  have h : Carries totalSpin (1 + dt k • interior m p c v) 0 :=
    (Carries.one _).add (Carries.smul _ (carries_network m c (vNet p) (tag (vAngles v))))
  simpa only [add_zero] using! (gate_carries m a b).mul h

theorem column_flow {B : Mat (Column m p) ℂ} (h : Carries totalSpin B r) {c v : ℝ}
    {a b : Record p k} (he : columnMat k c v B a b ≠ 0) : flow b = flow a + r := by
  rw [columnMat,Matrix.of_apply,cutTransfer,Matrix.of_apply] at he
  have hh := ((Carries.ofFn (fun i => tick_carries m k c v (a i) (b i))).mul h).closed
    (right_ne_zero_of_mul he)
  rw [sum_sub_distrib] at hh
  unfold flow
  omega

theorem tm_flow (m : ℕ) {c v : ℝ} {a b : Record p k} (he : TM m p k c v a b ≠ 0) :
    flow b = flow a := by
  simpa using column_flow (m := m) (c := c) (v := v) (a := a) (b := b) (Carries.one _) he

end QXY
