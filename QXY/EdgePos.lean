module

public import QXY.Cover
import Mathlib.Tactic.Positivity

/-! The magnetization-basis expansion on arbitrary bond sets. -/

@[expose] public section
noncomputable section

open Classical Matrix Finset
open scoped ComplexConjugate

namespace QXY

variable {X E D : Type} [Fintype X] [DecidableEq X] [Fintype D] [DecidableEq D] [Fintype E]

omit [DecidableEq D] in
theorem realNN_trace {A : Mat D ℂ} (h : ∀ i j, RealNN (A i j)) : RealNN A.trace :=
  realNN_sum fun i _ => h i i

theorem good_of_entries {L : Type} {F : L → Mat D ℂ} (h : ∀ l i j, RealNN (F l i j)) :
    TraceGood F := by
  intro w
  apply realNN_trace
  induction w with
  | nil =>
    intro i j
    simp only [List.map_nil,List.prod_nil,Matrix.one_apply]
    split
    · exact ⟨1,zero_le_one,Complex.ofReal_one.symm⟩
    exact ⟨0,le_rfl,Complex.ofReal_zero.symm⟩
  | cons l w ih =>
    intro i j
    rw [List.map_cons,List.prod_cons,Matrix.mul_apply]
    exact realNN_sum fun k _ => (h l i k).mul (ih k j)

theorem spin_entries (m : ℕ) (x : X) (b : Bool) (σ τ : Spins m X) :
    RealNN (siteSpin m x b σ τ) := by
  rw [siteSpin,slot_apply]
  split
  · cases b
    · exact ⟨_,plus_nn m (σ x) (τ x),rfl⟩
    · exact ⟨_,plus_nn m (τ x) (σ x),rfl⟩
  exact ⟨0,le_rfl,Complex.ofReal_zero.symm⟩

omit [Fintype E] in
theorem edge_good (m : ℕ) (g : Net E X) : TraceGood (edgeOp m g) := by
  apply good_of_entries
  intro a σ τ
  rw [edgeOp,Matrix.mul_apply]
  exact realNN_sum fun k _ => (spin_entries _ _ _ _ _).mul (spin_entries _ _ _ _ _)

theorem netZ_upper {c : ℝ} (hc : 0 ≤ c) (m : ℕ) (g : Net E X)
    {u : Tags E} (hu : ∀ a, ‖u a‖ ≤ 1) :
    netZ m c g u ≤ netZ m c g (neutral E) :=
  realZ_upper hc (edge_good m g) hu

theorem netZ_conj (m : ℕ) (c : ℝ) (g : Net E X) (u : Tags E) :
    netZ m c g (fun a => conj (u a)) = netZ m c g u := by
  refine (realZ_sum c (edge_good m g) (fun a => conj (u a))).unique ?_
  refine (realZ_sum c (edge_good m g) u).congr_fun fun n => ?_
  refine sum_congr rfl fun p _ => ?_
  have h (w : List (E × Bool)) : wordProd (fun a => conj (u a)) w = conj (wordProd u w) := by
    induction w with
    | nil => simp [wordProd]
    | cons a w ih =>
      change conj (u a) * wordProd (fun a => conj (u a)) w = conj (u a * wordProd u w)
      rw [map_mul,ih]
  rw [h,Complex.conj_re]

end QXY
