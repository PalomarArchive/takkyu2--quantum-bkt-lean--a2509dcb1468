module

public import QXY.FilmIntervals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Compare the positive terms to just the flatter negative terms at the outer endpoint. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Mosaic

open QXY.Ray QXY.Pulse Real

variable {a b c d k l n i j r s : ℕ} {x y z t h u v q : ℝ}
variable {A B : List Dot} {o : Dot} {f g : Dot → ℝ}

namespace Tilt
variable (T : Tilt)

def select (o : Dot) :=
  if o.d*(256+o.r) ≤ 22400+o.d*o.p ∧ o.d ≤ T.cost then T.blue o else 0

def special (o : Dot) := read (T.select o)

def strict (o : Dot) : Bool :=
  T.red o == 0 || (22400+o.d*o.p ≤ o.d*(256+o.r) && T.cost ≤ o.d)

def edgeOK (A : List Dot) : Bool :=
  A.all T.strict && T.rising A 256 ≤ (totals A T.select 256).lo

theorem edge_estimate (hh : T.edgeOK A = true) :
    canvas A T.plus 16 ≤ canvas A T.special 16 := by
  have hv := (totals_ok A T.red 256).cmp (totals_ok A T.select 256)
    (of_decide_eq_true (Bool.and_eq_true _ _ |>.mp hh).2)
  rw [show (↑(256:ℕ)/16:ℝ) = 16 by norm_num] at hv
  exact hv

theorem narrow (hh : T.edgeOK A = true) (ho : o ∈ A) (hp : T.plus o ≠ 0) :
    o.steep ∧ T.rate ≤ o.damp := by
  have ht := List.all_eq_true.mp (Bool.and_eq_true _ _ |>.mp hh).1 o ho
  simp only [strict,Bool.or_eq_true,beq_iff_eq,Bool.and_eq_true,decide_eq_true_eq] at ht
  rcases ht with hs|hs
  · exact (hp (by rw [plus,hs,read,Nat.cast_zero,zero_div])).elim
  exact ⟨hs.1,div_le_div_of_nonneg_right (by exact_mod_cast hs.2) (by norm_num)⟩

theorem wide (hp : T.special o ≠ 0) : o.mild ∧ o.damp ≤ T.rate := by
  by_cases h : o.d*(256+o.r) ≤ 22400+o.d*o.p ∧ o.d ≤ T.cost
  · exact ⟨h.1,div_le_div_of_nonneg_right (by exact_mod_cast h.2) (by norm_num)⟩
  exact (hp (by rw [special,select,ite_eq_right h,read,Nat.cast_zero,zero_div])).elim

theorem edge (hh : T.edgeOK A = true) (hx : 16 ≤ x) :
    canvas A T.plus x ≤ canvas A T.minus x := by
  refine (outside hx T.plus_nn (fun _ => read_nn _) (fun _ ho => T.narrow hh ho)
      (fun _ _ => T.wide) (T.edge_estimate hh)).trans ?_
  unfold canvas collect
  refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_ (Dot.light_nn _ _)
  simp only [select]
  split
  · exact le_rfl
  rw [read,Nat.cast_zero,zero_div]
  exact T.minus_nn _

end Tilt

end QXY.Mosaic
