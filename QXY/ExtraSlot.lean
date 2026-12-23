module

public import QXY.SymTrace
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Adding one idle slot gives a lower bound for every trace of a word of nonnegative letters.
The insertion of a slot in a permutation has exactly k + 1 choices. -/

@[expose] public section
noncomputable section

open Classical Matrix Finset Equiv

namespace QXY

variable {D L : Type} [Fintype D] [DecidableEq D] {k : ℕ} {F : L → Mat D ℝ}

theorem act_nn {A : Mat D ℝ} (h : PositiveEntries A) (k : ℕ) : PositiveEntries (act k A) := by
  apply PositiveEntries.sum
  intro i _ x y
  rw [slot_apply]
  split
  · exact h _ _
  exact le_rfl

theorem acted_nn (h : ∀ l, PositiveEntries (F l)) (k : ℕ) (w : List L) :
    PositiveEntries (acted k F w) := by
  induction w with
  | nil => exact positive_one
  | cons l w ih => exact (act_nn (h l) k).mul ih

def extendSlot (d : D) (x : Multi k D) : Multi (k+1) D := Fin.cons d x

omit [Fintype D] [DecidableEq D] in
theorem extendSlot_inj (d : D) : Function.Injective (extendSlot (k := k) d) := by
  intro x y h
  funext j
  simpa only [extendSlot, Fin.cons_succ] using congrFun h j.succ

theorem act_extra {A : Mat D ℝ} (h : PositiveEntries A)
    (d : D) (x y : Multi k D) :
    act k A x y ≤ act (k+1) A (extendSlot d x) (extendSlot d y) := by
  rw [act,act,Matrix.sum_apply,Matrix.sum_apply,Fin.sum_univ_succ (n := k)]
  refine le_add_of_nonneg_of_le ?_ (sum_le_sum fun j _ => ?_)
  · rw [slot_apply]; split; exact h _ _; exact le_rfl
  rw [slot_apply, slot_apply]
  split
  · next hx =>
    rw [ite_eq_left]
    · simp [extendSlot]
    intro i
    refine Fin.cases ?_ ?_ i
    · simp [extendSlot]
    intro t ht
    simp only [extendSlot,Fin.cons_succ]
    exact hx t (fun e => ht (congrArg Fin.succ e))
  split; exact h _ _; exact le_rfl

theorem acted_extra (h : ∀ l, PositiveEntries (F l)) (d : D) (w : List L)
    (x y : Multi k D) :
    acted k F w x y ≤ acted (k+1) F w (extendSlot d x) (extendSlot d y) := by
  induction w generalizing x y with
  | nil =>
    simp [acted, Matrix.one_apply, (extendSlot_inj d).eq_iff]
  | cons l w ih =>
    change (act k (F l) * acted k F w) x y ≤
      (act (k+1) (F l) * acted (k+1) F w) _ _
    rw [Matrix.mul_apply, Matrix.mul_apply]
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
      (subset_univ (univ.image (extendSlot (k := k) d))) (fun z _ _ =>
        mul_nonneg (act_nn (h l) _ _ _) (acted_nn h _ w _ _)))
    rw [sum_image (extendSlot_inj d).injOn]
    exact sum_le_sum fun z _ => mul_le_mul (act_extra (h l) d _ _) (ih z y)
      (acted_nn h _ w _ _) (act_nn (h l) _ _ _)

omit [Fintype D] [DecidableEq D] in
theorem insert_slot [Nonempty D] (p : Perm (Fin k)) (j : Fin (k+1)) (x : Multi k D) :
    ∃ d : D, (extendSlot d x) ∘ (Perm.decomposeFin.symm (j,p)) = extendSlot d (x ∘ p) := by
  refine Fin.cases ?_ (fun i => ?_) j
  · obtain ⟨d⟩ := ‹Nonempty D›
    refine ⟨d,?_⟩
    funext a
    refine Fin.cases ?_ (fun t => ?_) a <;> simp [extendSlot]
  refine ⟨x i,?_⟩
  funext a
  refine Fin.cases ?_ (fun t => ?_) a
  · simp [extendSlot]
  by_cases he : p t = i
  · simp [extendSlot,he]
  simp [extendSlot, swap_apply_def, he]

theorem extra_sum [Nonempty D] (h : ∀ l, PositiveEntries (F l)) (w : List L)
    (p : Perm (Fin k)) (j : Fin (k+1)) :
    ∑ x, acted k F w x (x ∘ p) ≤
      ∑ y, acted (k+1) F w y (y ∘ Perm.decomposeFin.symm (j,p)) := by
  let q := Perm.decomposeFin.symm (j,p)
  let e : D × Multi k D ≃ Multi (k+1) D := Fin.consEquiv (fun _ => D)
  rw [← e.sum_comp (fun y => acted (k+1) F w y (y ∘ q)), Fintype.sum_prod_type, sum_comm (s := (univ : Finset D))]
  refine sum_le_sum fun x _ => ?_
  obtain ⟨d,hd⟩ := insert_slot p j x
  refine le_trans ?_ (single_le_sum (fun a _ => acted_nn h _ w _ _) (mem_univ d))
  change _ ≤ acted (k+1) F w (extendSlot d x) (extendSlot d x ∘ Perm.decomposeFin.symm (j,p))
  rw [hd]
  exact acted_extra h d w _ _

theorem symTr_nn (h : ∀ l, PositiveEntries (F l)) (w : List L) (k : ℕ) :
    0 ≤ symTr k (acted k F w) := by
  rw [symTr_apply]
  exact mul_nonneg (by positivity) (sum_nonneg fun _ _ => sum_nonneg fun _ _ => acted_nn h _ w _ _)

theorem symTr_next [Nonempty D] (h : ∀ l, PositiveEntries (F l)) (w : List L) (k : ℕ) :
    symTr k (acted k F w) ≤ symTr (k+1) (acted (k+1) F w) := by
  rw [symTr_apply,symTr_apply, ← Perm.decomposeFin.symm.sum_comp
    (fun p => ∑ x, acted (k+1) F w x (x ∘ p)), Fintype.sum_prod_type]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (sum_le_sum (fun j _ => sum_le_sum (fun p _ => extra_sum h w p j))) (by positivity))
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc, Nat.factorial_succ,
    Nat.cast_mul, _root_.mul_inv_rev, mul_assoc _ (↑(k+1 : ℕ) : ℝ)⁻¹, inv_mul_cancel₀ (by positivity),
    mul_one]

end QXY
