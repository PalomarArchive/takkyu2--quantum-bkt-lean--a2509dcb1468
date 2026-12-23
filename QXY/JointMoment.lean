module

public import QXY.TwoMeters
public import QXY.JoinTime
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Thermal moments of directed clock counts jointly with arbitrary endpoint measurements. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Mark

open Matrix NormedSpace QXY.Ray QXY.Rough
open scoped Matrix.Norms.Operator

variable {m n : ℕ} {σ τ : State m n} {S : Finset (Site n)}
  {a c ρ : ℝ} {g : Arc n → ℝ}

def raiseRate (a : ℝ) (g : Arc n → ℝ) (v : Arc n) := a * Real.exp (g v)

def overhead (g : Arc n → ℝ) := ∑ v, (Real.exp (g v)-1)

def readingCost (g : Arc n → ℝ) (u : List (Arc n)) :=
  ∑ v, g v * (Ray.frequency v u:ℝ)

theorem count_step (g : Arc n → ℝ) (v : Arc n) (u : List (Arc n)) :
    readingCost g (v::u) = g v + readingCost g u := by
  simp only [readingCost,Ray.frequency,List.map_cons,List.sum_cons,Nat.cast_add,
    mul_add,sum_add_distrib]
  congr 1
  rw [sum_eq_single_of_mem v (mem_univ _) (fun a _ ha => by simp [Ne.symm ha])]
  simp

theorem fact_raise (a : ℝ) (g : Arc n → ℝ) (u : List (Arc n)) :
    factor (raiseRate a g) u = Real.exp (readingCost g u)*factor (fun _ => a) u := by
  induction u with
  | nil => simp [readingCost,Ray.frequency,factor]
  | cons v u ih =>
    change raiseRate a g v * factor (raiseRate a g) u = _ * (a * factor (fun _ => a) u)
    rw [ih,count_step,Real.exp_add,raiseRate]; ring

theorem entry_raise (a : ℝ) (g : Arc n → ℝ) (σ τ : State m n) (t : Term n) :
    entry (raiseRate a g) σ τ t = stepEntry a σ τ t * Real.exp (readingCost g (word t)) := by
  rw [← const_entry,entry,entry,fact_raise]
  ring

theorem joint_moment (hn : Even (side n)) (ha : 0 < a) (hc : 0 ≤ c) (ht : 1 ≤ a+c)
    (hg : ∀ v, 0 ≤ g v) (m : ℕ) (S : Finset (Site n)) :
    (exp (gen m n (raiseRate a g)) * metered a c S m).trace ≤
      Real.exp (a*cap m^2*overhead g) * part m n (a+c) := by
  let A := kinetic m n 1
  let E := gen m n (fun v => Real.exp (g v)-1)
  have he : gen m n (raiseRate a g) = a • (A+E) := by
    unfold A E kinetic
    rw [← gen_add,gen_scale]
    apply congrArg (gen m n)
    funext v
    unfold raiseRate
    ring
  have hf : ∀ x : ℝ, exp (x • A) = evol m n x := fun x => by
    unfold A evol
    rw [kinetic_scale,mul_one]
  have hg' := gen_bound m (fun v => sub_nonneg.mpr (Real.one_le_exp (hg v)))
  have hz : 0 < (exp ((a+c) • A)).trace := by rw [hf]; exact part_pos ..
  have hh : (exp (diagonal (extent (m:=m) S)) * exp ((a+c) • A)).trace ≤
      (exp ((a+c) • A)).trace := by rw [hf]; exact diagonal_bill hn ht m S
  have hu := joined_time ha hc (A:=A) (gen_symm _ fun _ => rfl) (isSymm_diagonal _)
    hg' hz hh
  change _ ≤ Real.exp (overhead g*cap m^2*a) * _ at hu
  rw [hf (a+c),hf c,← he,show overhead g*cap m^2*a=a*cap m^2*overhead g by ring] at hu
  exact hu

end QXY.Mark
