module

public import QXY.Mask
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Summing the site labels, including tests requiring bad labels on prescribed subsets. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Ray

variable {X : Type} [Fintype X] [DecidableEq X]

theorem sum_select (f g : X → ℝ) :
    (∑ B : Finset X, ∏ x, if x ∈ B then f x else g x) = ∏ x, (f x + g x) := by
  rw [prod_add]
  have he : (univ : Finset X).powerset = univ := by ext; simp
  rw [he]
  refine sum_congr rfl fun B _ => ?_
  rw [prod_ite]
  congr 2 <;> ext <;> simp

theorem select_subset (f g : X → ℝ) (S : Finset X) :
    (∑ B : Finset X, (∏ x, if x ∈ B then f x else g x) * bit (S ⊆ B)) =
      ∏ x, if x ∈ S then f x else (f x + g x) := by
  let k (x : X) := if x ∈ S then 0 else g x
  refine Eq.trans ?_ ((sum_select f k).trans ?_)
  · refine sum_congr rfl fun B _ => ?_
    by_cases h : S ⊆ B
    · rw [bit_true h,mul_one]
      refine prod_congr rfl fun x _ => ?_
      by_cases hx : x ∈ B
      · simp [hx]
      simp [hx,k,mt (@h x) hx]
    obtain ⟨x,hx,hb⟩ := not_subset.mp h
    rw [bit_false h,mul_zero]
    exact (prod_eq_zero (mem_univ x) (by simp [hb,hx,k])).symm
  exact prod_congr rfl fun x _ => by by_cases hx : x ∈ S <;> simp [hx,k]

variable {m n d : ℕ} {p : Settings} (σ τ : State m n) (s : Script n d)

theorem sum_showing (hl : Large p m) :
    (∑ B, showing p σ τ B s) = law p.t s * physical σ τ s := by
  unfold showing physical paint label
  rw [← sum_mul,← mul_sum,sum_select (fun x => bad p σ τ x s) (fun x => good p σ τ x s)]
  by_cases h : Fits σ τ s
  · simp only [split_site hl h,mul_assoc]
  simp [bit_false h]

def defect (p : Settings) (σ : State m n) (s : Script n d) (x : Site n) :=
  if Central m (σ x).val ∧ Few p.K x s then tiny else 1

theorem defect_nn (p : Settings) (x : Site n) : 0 ≤ defect p σ s x := by
  rw [defect]
  split
  · exact tiny_pos.le
  exact zero_le_one

theorem require_bad (hl : Large p m) (S : Finset (Site n)) :
    (∑ B, showing p σ τ B s * bit (S ⊆ B)) ≤
      law p.t s * physical σ τ s * ∏ x ∈ S, defect p σ s x := by
  by_cases h : Fits σ τ s
  · simp only [showing,bit_true h,mul_one,physical,paint,label,mul_assoc,← mul_sum]
    rw [select_subset (fun x => bad p σ τ x s) (fun x => good p σ τ x s)]
    apply mul_le_mul_of_nonneg_left _ ((law_weight p.positive.le d).nn s)
    have he : (∏ x ∈ S, defect p σ s x) = ∏ x, if x ∈ S then defect p σ s x else 1 := by
      rw [prod_ite_mem,univ_inter]
    rw [he,← prod_mul_distrib]
    refine prod_le_prod₀ ?_ ?_
    · intro x _
      split
      · exact bad_nn ..
      exact add_nonneg (bad_nn ..) (good_nn ..)
    intro x _
    by_cases hx : x ∈ S
    · rw [ite_eq_left hx,ite_eq_left hx,defect]
      split
      · next h' => rw [mul_comm]; exact bad_typical hl h h'.1 h'.2
      rw [mul_one]; exact bad_le ..
    rw [ite_eq_right hx,ite_eq_right hx,split_site hl h,mul_one]
  simp [showing,physical,bit_false h]

end QXY.Ray
