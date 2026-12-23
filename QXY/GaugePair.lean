module

public import QXY.SymmetricPrice
public import QXY.ColdMeter
public import QXY.LocalPrice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Insert the magnetometer on both ends of a short interval while measuring directed counts. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Polar

open Matrix NormedSpace QXY.Ray QXY.Rough QXY.Mark
open scoped Matrix.Norms.Operator

variable {m n : ℕ} {σ τ : State m n} {S : Finset (Site n)}
  {a c ρ : ℝ} {g : Arc n → ℝ}

def Normal (m n : ℕ) (t : ℝ) := ∀ S : Finset (Site n), Sparse S →
    ∑ σ, Real.exp (∑ x ∈ S, signal (σ x)) * evol m n t σ σ ≤ part m n t

def extent (S : Finset (Site n)) (σ : State m n) := ∑ x ∈ S, signal (σ x)
def measuredPair (a c : ℝ) (σ τ : State m n) (x : Site n) :=
  c/(a+c)/2 * (signal (σ x)+signal (τ x))

theorem diagonal_bill (ht : Normal m n (a+c)) (hs : Sparse S) :
    (exp (diagonal (extent (m:=m) S)) * evol m n (a+c)).trace ≤ part m n (a+c) := by
  rw [diagonal_exp,trace]
  simp only [diag_apply,diagonal_mul,Function.comp_apply,extent]
  exact ht S hs

def metered (a c : ℝ) (S : Finset (Site n)) (m : ℕ) :=
  exp ((c/(a+c)/2) • diagonal (extent S)) * evol m n c *
    exp ((c/(a+c)/2) • diagonal (extent S))

theorem metered_cell (a c : ℝ) (S : Finset (Site n)) (σ τ : State m n) :
    metered a c S m τ σ = Real.exp (∑ x ∈ S, measuredPair a c σ τ x)*evol m n c τ σ := by
  simp only [metered,diagonal_scaled,mul_diagonal,diagonal_mul,measuredPair,← mul_sum,
    sum_add_distrib,extent]
  rw [mul_add,Real.exp_add]
  ring


theorem joint_moment (ha : 0 < a) (hc : 0 ≤ c) (ht : Normal m n (a+c))
    (hg : Opposed g) (hs : Sparse S) :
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
  have hg' := hg.cost m
  have hz : 0 < (exp ((a+c) • A)).trace := by rw [hf]; exact part_pos ..
  have hh : (exp (diagonal (extent (m:=m) S)) * exp ((a+c) • A)).trace ≤
      (exp ((a+c) • A)).trace := by rw [hf]; exact diagonal_bill ht hs
  have hu := signed_joint ha hc (X:=A) (gen_symm _ fun _ => rfl) (isSymm_diagonal _)
    hg' hz hh
  change _ ≤ Real.exp (overhead g*cap m^2*a) * _ at hu
  rw [hf (a+c),hf c,← he,show overhead g*cap m^2*a=a*cap m^2*overhead g by ring] at hu
  exact hu

end QXY.Polar
