module

public import QXY.JointSets
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Charge disjoint parent witnesses to their input marks, allowing arbitrary deterministic ties. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Cluster

open QXY.Ray QXY.Rough

variable {I J : Type}
variable {P : Mean (Finset I)} {Q : Mean (Finset J)} {p : I → ℝ} {q : J → ℝ}

abbrev Book (I J : Type) := J → Finset (Finset I)

variable {B : Book I J} {S : Finset J} {F A : Finset I}

def Records (B : Book I J) (S : Finset J) (F A : Finset I) :=
  F ⊆ A ∧ ∃ d : J → Finset I, (∀ x ∈ S, d x ∈ B x ∧ d x ⊆ A ∧ Disjoint (d x) F) ∧
    ∀ x ∈ S, ∀ y ∈ S, x ≠ y → Disjoint (d x) (d y)

def Due (B : Book I J) (p : I → ℝ) (q : J → ℝ) :=
  ∀ y, (∑ W ∈ B y, ∏ x ∈ W, p x) ≤ q y

theorem Records.step {y : J} (hy : y ∉ S) (hr : Records B (insert y S) F A) :
    ∃ W ∈ B y, Disjoint W F ∧ Records B S (W ∪ F) A := by
  obtain ⟨hf,d,hd,he⟩ := hr
  obtain ⟨hb,ha,hf'⟩ := hd y (mem_insert_self ..)
  refine ⟨_,hb,hf',union_subset ha hf,d,?_,?_⟩
  · intro x hx
    obtain ⟨h₁,h₂,h₃⟩ := hd x (mem_insert_of_mem hx)
    exact ⟨h₁,h₂,disjoint_union_right.mpr ⟨he x (mem_insert_of_mem hx) y
      (mem_insert_self ..) (by rintro rfl; contradiction),h₃⟩⟩
  exact fun x hx z hz => he x (mem_insert_of_mem hx) z (mem_insert_of_mem hz)

theorem Joint.record (hp : Joint P p) (hn : ∀ i, 0 ≤ p i) (hh : ∀ j, 0 ≤ q j)
    (hd : Due B p q) (S : Finset J) (F : Finset I) :
    P (fun A => bit (Records B S F A)) ≤ (∏ j ∈ S, q j) * ∏ i ∈ F, p i := by
  induction S using Finset.induction_on generalizing F with
  | empty =>
    simpa using (P.mono (f:=fun A => bit (Records B ∅ F A))
      (g:=fun A => bit (F ⊆ A)) fun _ => bit_mono (fun h => h.1)).trans (hp F)
  | @insert y S hy ih =>
    let D := (B y).filter fun W => Disjoint W F
    have hv (A) : bit (Records B (insert y S) F A) ≤
        ∑ W ∈ D, bit (Records B S (W ∪ F) A) := by
      by_cases h : Records B (insert y S) F A
      · obtain ⟨W,hw,hf,hu⟩ := Records.step hy h
        rw [bit_true h]
        exact (bit_true hu).symm.le.trans (single_le_sum (f:=fun W => bit (Records B S (W ∪ F) A))
          (fun _ _ => bit_nn _) (mem_filter.mpr ⟨hw,hf⟩))
      rw [bit_false h]
      exact sum_nonneg fun _ _ => bit_nn _
    refine (P.mono hv).trans ?_
    rw [P.total (fun W A => bit (Records B S (W ∪ F) A)),prod_insert hy]
    refine le_trans (b:=(∑ W ∈ D, ∏ i ∈ W, p i) * ((∏ j ∈ S, q j) * ∏ i ∈ F, p i)) ?_ ?_
    · rw [sum_mul]
      refine sum_le_sum fun W hw => (ih _).trans_eq ?_
      rw [prod_union (mem_filter.mp hw).2]
      ring
    rw [mul_assoc (q y)]
    apply mul_le_mul_of_nonneg_right _ (mul_nonneg (prod_nonneg fun _ _ => hh _)
      (prod_nonneg fun _ _ => hn _))
    exact (sum_le_sum_of_subset_of_nonneg (filter_subset ..)
      (fun _ _ _ => prod_nonneg fun _ _ => hn _)).trans (hd y)

theorem Joint.pass (hp : Joint P p) (hn : ∀ i, 0 ≤ p i) (hh : ∀ j, 0 ≤ q j)
    (hd : Due B p q) (v : Finset I → Finset J)
    (hw : ∀ A, Records B (v A) ∅ A) : Joint (P.map v) q := by
  intro S
  have hv (A) (h : S ⊆ v A) : Records B S ∅ A := by
    obtain ⟨hf,d,hd,he⟩ := hw A
    exact ⟨hf,d,fun _ hx => hd _ (h hx),fun _ hx _ hy => he _ (h hx) _ (h hy)⟩
  change P (fun A => bit (S ⊆ v A)) ≤ _
  simpa using (P.mono (f:=fun A => bit (S ⊆ v A)) fun A => bit_mono (hv A)).trans
    (hp.record hn hh hd S ∅)

end QXY.Cluster
