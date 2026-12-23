module

public import QXY.MonomialLaw
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A conditional ratio test suffices for every repeated monomial on a face. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Cascade

open QXY.Mark QXY.Ray QXY.Polar

variable {I : Type} {S T A B : Finset I} {i j : I} {w f g e d : I → ℝ} {b : I → I → ℝ}
    {m l : ℕ} {x y z : ℝ}
variable {M u r p a v D R : ℝ} {q φ ψ : Finset I → ℝ} {F : Mark.Field I}
  {t : I → ℝ} {k : I}

theorem select_list (T B : Finset I) (hw : ∀ i, 1 ≤ w i) (L : List I) :
    ∃ C : Finset I, (∏ j ∈ C, w j) ≤ chain w L ∧
      ∀ A ⊆ T, chain (seen (A ∪ B)) L = bit (C ⊆ A) := by
  induction L with
  | nil => exact ⟨∅,by simp [chain],by simp [chain,bit]⟩
  | cons i L ih =>
    obtain ⟨C,hc,he⟩ := ih
    have hm : (∏ j ∈ C, w j) ≤ chain w (i::L) := by
      rw [chain]
      exact hc.trans (le_mul_of_one_le_left
        (chain_pos (fun j => zero_lt_one.trans_le (hw j)) _).le (hw i))
    by_cases hb : i ∈ B
    · exact ⟨C,hm,fun A hA => by rw [chain,he A hA,seen,bit_true (mem_union_right A hb),one_mul]⟩
    refine ⟨insert i C,?_,?_⟩
    · by_cases ht : i ∈ C
      · rwa [insert_eq_of_mem ht]
      rw [prod_insert ht,chain]
      exact mul_le_mul_of_nonneg_left hc (zero_le_one.trans (hw i))
    intro A hA
    rw [chain,he A hA,seen,mem_union,or_iff_left hb,insert_subset_iff]
    by_cases hi : i ∈ A <;> simp [hi,bit]

theorem coeff_out (q : Finset I → ℝ) (ha : ¬A ⊆ T) : coeff T q A = 0 :=
  sum_eq_zero fun _ h => mul_eq_zero_of_right _
    (bit_false fun he => ha (he.trans (mem_powerset.mp h)))

theorem Reads.list (h : Reads T q w r M) (hw : ∀ i, 1 ≤ w i) (B S : Finset I) :
    MomentTest T.powerset q (fun A => seen (A ∪ B)) S w M := by
  intro L _
  obtain ⟨C,hc,he⟩ := select_list T B hw L
  rw [avg_congr (g:=fun A => bit (C ⊆ A)) (fun _ ha => he _ (mem_powerset.mp ha))]
  change 0 ≤ coeff T q C ∧ coeff T q C ≤ _
  by_cases ht : C ⊆ T
  · exact ⟨h.nn C ht,(h.cap hw ht).trans (mul_le_mul_of_nonneg_right hc h.pos.le)⟩
  rw [coeff_out _ ht]
  exact ⟨le_rfl,mul_nonneg (chain_pos (fun j => zero_lt_one.trans_le (hw j)) _).le h.pos.le⟩

theorem Reads.slice (h : Reads T q w r M) (hw : ∀ i, 1 ≤ w i)
    (ht : Chronology F S t e) (hs : insert i T ∪ B ⊆ S)
    (hi : i ∉ T ∪ B) (hR : F.h * ∑ j ∈ S, w j ≤ R) :
    SliceTest F S i T.powerset q (fun A => A ∪ B) w M R := by
  refine ⟨hs (mem_union_left _ (mem_insert_self ..)),⟨t,e,ht⟩,?_,?_,h.pos.le,hw,hR,?_⟩
  · intro A ha
    exact (union_subset_union ((mem_powerset.mp ha).trans (subset_insert ..)) (Subset.refl _)).trans hs
  · intro A ha h'
    exact hi (union_subset_union (mem_powerset.mp ha) (Subset.refl _) h')
  simpa only [union_insert] using h.list hw (insert i B) S

end QXY.Cascade
