module

public import QXY.Enclosure
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The three causes of a deficit, and their respective exponential prices. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Mark

open QXY.Ray QXY.Rough

variable {m n : ℕ} {σ τ : State m n} {x : Site n} {c : ℝ} {u : List (Arc n)}

abbrev Check (x : Site n) := Option (Option ↥(near x))

def localCount (x : Site n) (u : List (Arc n)) := ∑ v ∈ near x, Ray.frequency v u

def shortage (x : Site n) (σ τ : State m n) (u : List (Arc n)) :=
  ¬enclosed σ τ x ∨ Crowded 58 u x ∨ 202 < localCount x u

def feeAt (x : Site n) : Check x → Arc n → ℝ
  | none => fun _ => 0
  | some none => fun v => if v ∈ near x then 3/8 else 0
  | some (some a) => fun v => if v = a.val then 3/4 else 0

theorem fee_loc (x : Site n) (t : Check x) : AtSite x (feeAt x t) := by
  intro v hv
  rcases t with _|(_|a)
  · rfl
  · exact ite_eq_right (mt mem_near.mp hv)
  exact ite_eq_right (fun (he : v = a.val) => hv (mem_near.mp (he.symm ▸ a.property)))

theorem fee_nn (x : Site n) (t : Check x) (v : Arc n) : 0 ≤ feeAt x t v := by
  rcases t with _|(_|a) <;> simp only [feeAt] <;> first | exact le_rfl | split <;> norm_num

theorem earn_clock (a : ↥(near x)) (ha : 58 < Ray.frequency a.val u) :
    22 ≤ spent (span m) c x (feeAt x (some (some a))) false σ τ u := by
  have hh : (59:ℝ) ≤ Ray.frequency a.val u := by exact_mod_cast ha
  have he : Real.exp (2*(3/4)) ≤ 23/5 :=
    Field.exp_fence (k := 128) (by decide) (by norm_num) (by norm_num) (by norm_num)
  rw [spent,readingCost,doubled,span_paid,sum_eq_single_of_mem a.val (mem_univ _)
    (fun v _ hv => by simp [feeAt,hv]),sum_eq_single_of_mem a.val (mem_univ _)
      (fun v _ hv => by simp [feeAt,hv])]
  simp only [feeAt,ite_true,Bool.false_eq_true,ite_false]
  linarith

theorem earn_star (ha : 202 < localCount x u) :
    22 ≤ spent (span m) c x (feeAt x (some none)) false σ τ u := by
  have hh : (203:ℝ) ≤ localCount x u := by exact_mod_cast ha
  have he : Real.exp (2*(3/8)) ≤ 17/8 :=
    Field.exp_fence (k := 128) (by decide) (by norm_num) (by norm_num) (by norm_num)
  have ht : ((near x).card:ℝ) ≤ 8 := by exact_mod_cast near_card x
  have hc : doubled (feeAt x (some none)) ≤ 8*((17/8-1)/2) := by
    rw [doubled,← sum_subset (subset_univ (near x)) (fun v _ hv => by simp [feeAt,hv])]
    refine (sum_le_sum (g := fun _ => (17/8-1)/2) (fun v hv => ?_)).trans ?_
    · simp only [feeAt,hv,ite_true]
      linarith
    rw [sum_const,nsmul_eq_mul]
    linarith
  have hr : readingCost (feeAt x (some none)) u = (3/8)*(localCount x u:ℝ) := by
    rw [readingCost,← sum_subset (subset_univ (near x)) (fun v _ hv => by simp [feeAt,hv]),
      localCount,Nat.cast_sum,mul_sum]
    exact sum_congr rfl fun v hv => by simp only [feeAt,hv,ite_true]
  rw [spent,hr,span_paid,ite_eq_right (by decide)]
  linarith

end QXY.Mark
