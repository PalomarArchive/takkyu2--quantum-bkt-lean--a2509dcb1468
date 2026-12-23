module

public import QXY.JoinedTime
public import QXY.MagnetTile
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Measuring both endpoint occupations on any subset at the full time fraction. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Mark

open Matrix NormedSpace QXY.Ray QXY.Rough
open scoped Matrix.Norms.Operator

variable {m n : ℕ} {σ τ : State m n} {S : Finset (Site n)}
  {a c ρ : ℝ} {g : Arc n → ℝ}

def vigour (j : Digit m) := mz j^2/(2*cap m)-2
def extent (S : Finset (Site n)) (σ : State m n) := ∑ x ∈ S, vigour (σ x)
def measuredPair (a c : ℝ) (σ τ : State m n) (x : Site n) :=
  c/(a+c)/2 * (vigour (σ x)+vigour (τ x))

theorem diagonal_exp {D : Type} [Fintype D] [DecidableEq D] (f : D → ℝ) :
    exp (diagonal f) = diagonal (Real.exp ∘ f) := by
  rw [Matrix.exp_diagonal]
  congr 1
  funext i
  rw [Function.comp_apply,Real.exp_eq_exp_ℝ]
  exact NormedSpace.map_exp (Pi.evalRingHom _ i) (continuous_apply _) f

theorem diagonal_scaled {D : Type} [Fintype D] [DecidableEq D] (s : ℝ) (f : D → ℝ) :
    exp (s • diagonal f) = diagonal (fun i => Real.exp (s*f i)) := by
  rw [← diagonal_smul, diagonal_exp]; rfl

theorem diagonal_bill (hn : Even (side n)) (hc : 1 ≤ c) (m : ℕ) (S : Finset (Site n)) :
    (exp (diagonal (extent (m:=m) S)) * evol m n c).trace ≤ part m n c := by
  rw [diagonal_exp,trace_mul_comm,trace]
  simp only [diag_apply,mul_diagonal,Function.comp_apply,extent,Real.exp_sum]
  exact subset_moment hn hc m S

def metered (a c : ℝ) (S : Finset (Site n)) (m : ℕ) :=
  exp ((c/(a+c)/2) • diagonal (extent S)) * evol m n c *
    exp ((c/(a+c)/2) • diagonal (extent S))

theorem metered_cell (a c : ℝ) (S : Finset (Site n)) (σ τ : State m n) :
    metered a c S m τ σ = Real.exp (∑ x ∈ S, measuredPair a c σ τ x)*evol m n c τ σ := by
  simp only [metered,diagonal_scaled,mul_diagonal,diagonal_mul,measuredPair,← mul_sum,
    sum_add_distrib,extent]
  rw [mul_add,Real.exp_add]
  ring

end QXY.Mark
