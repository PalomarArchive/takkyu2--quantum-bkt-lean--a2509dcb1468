module

public import QXY.StarStep
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Product upper bounds for specified sets with several types of marks. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Cluster

open QXY.Ray QXY.Rough

variable {I J : Type}
variable {P : Mean (Finset I)} {Q : Mean (Finset J)} {p : I → ℝ} {q : J → ℝ}

def Joint {I : Type} (P : Mean (Finset I)) (p : I → ℝ) :=
  ∀ S : Finset I, P (fun A => bit (S ⊆ A)) ≤ ∏ i ∈ S, p i

def merge (P : Mean (Finset I)) (Q : Mean (Finset J)) :=
  P.bind fun A => Q.map A.disjSum

theorem disj_subset {S A : Finset I} {T B : Finset J} :
    S.disjSum T ⊆ A.disjSum B ↔ S ⊆ A ∧ T ⊆ B :=
  ⟨fun h => ⟨fun _ hx => inl_mem_disjSum.mp (h (inl_mem_disjSum.mpr hx)),
    fun _ hx => inr_mem_disjSum.mp (h (inr_mem_disjSum.mpr hx))⟩,
   fun h => disjSum_mono h.1 h.2⟩

theorem Joint.merge (hp : Joint P p) (hq : Joint Q q) :
    Joint (Cluster.merge P Q) (Sum.elim p q) := by
  intro V
  suffices ∀ (S : Finset I) (T : Finset J), Cluster.merge P Q
      (fun A => bit (S.disjSum T ⊆ A)) ≤ ∏ i ∈ S.disjSum T, Sum.elim p q i by
    simpa only [toLeft_disjSum_toRight] using this V.toLeft V.toRight
  intro S T
  rw [prod_disjSum]
  have he (A : Finset I) : Q (fun B => bit (S.disjSum T ⊆ A.disjSum B)) =
      Q (fun B => bit (T ⊆ B)) * bit (S ⊆ A) := by
    by_cases h : S ⊆ A
    · simp [disj_subset,h,bit_true]
    simp [disj_subset,h,bit_false,Q.const]
  change P (fun A => Q (fun B => bit (S.disjSum T ⊆ A.disjSum B))) ≤ _
  simp only [he,P.scale,Sum.elim_inl,Sum.elim_inr]
  rw [mul_comm]
  exact mul_le_mul (hp S) (hq T) (Q.nonneg fun _ => bit_nn _) ((P.nonneg fun _ => bit_nn _).trans (hp S))

theorem joint_coins [Fintype I] [DecidableEq I] (t : Chance) :
    Joint (coins t (univ : Finset I).toList) (fun _ => t.prob) := by
  intro S
  have hh := coins_product t (s:=S) (nodup_toList univ) (by simp) (fun _ => 0)
  simp only [zero_add,← bit_subset] at hh
  exact hh.le

theorem joint_tame {a : ℝ} (h : Tame P a) : Joint P (fun _ => a) := by
  intro S
  simpa using h S

end QXY.Cluster
