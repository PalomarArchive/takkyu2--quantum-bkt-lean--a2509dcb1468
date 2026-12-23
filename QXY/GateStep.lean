module

public import QXY.Tick
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Positivity

/-! Horizontal gates with at most one active crossing incident on each column, followed
by a vertical Euler step. Multiple commuting events do not change the generator. -/

@[expose] public section
noncomputable section

open Classical Filter Topology Matrix Finset NormedSpace
open scoped Matrix.Norms.Operator

namespace QXY

variable {D I : Type} [Fintype D] [DecidableEq D] [Fintype I] {n : ℕ}

def gate (L R : I → Mat D ℂ) : Option I → Option I → Mat D ℂ
  | none, none => 1
  | some a, none => L a
  | none, some b => R b
  | some _, some _ => 0

def parallelGate (L R : I → Mat D ℂ) (a : Coord n → Option I) :=
  tensor fun x => gate L R (a (x-1)) (a x)

omit [Fintype I] [Fintype D] in
theorem empty_gate (L R : I → Mat D ℂ) :
    parallelGate (n := n) L R (fun _ => none) = 1 := tensor_one

omit [Fintype I] in
theorem single_gate (L R : I → Mat D ℂ) (x : Coord n) (i : I) :
    parallelGate L R (picked x i) = atSlot (x+1) (L i) * atSlot x (R i) := by
  change tensor _ = tensor (here (x+1) (L i)) * tensor (here x (R i))
  rw [tensor_mul]
  congr 1
  funext y
  have h : x+1 ≠ x := by simp [one_ne_zero_coord]
  by_cases e : y = x
  · subst y
    simp [picked,here,gate,one_ne_zero_coord,h.symm]
  by_cases d : y = x+1
  · simp [picked,here,gate,d,h]
  simp [picked,here,gate,sub_eq_iff_eq_add,d,e]

def columnGenerator (r : Coord n → I → ℂ) (L R : I → Mat D ℂ) (V : Mat D ℂ) :=
  (∑ x, ∑ i, r x i • (atSlot (x+1) (L i) * atSlot x (R i))) + ∑ x : Coord n, atSlot x V

def gateStep (r : Coord n → I → ℂ) (L R : I → Mat D ℂ) (V : Mat D ℂ) (t : ℝ) :=
  gas r (parallelGate L R) t * tensor (fun _ : Coord n => 1 + t • V)

theorem gateStep_zero (r : Coord n → I → ℂ) (L R : I → Mat D ℂ) (V : Mat D ℂ) :
    gateStep r L R V 0 = 1 := by
  simp [gateStep,gas_zero,empty_gate,tensor_one]

theorem gateStep_deriv (r : Coord n → I → ℂ) (L R : I → Mat D ℂ) (V : Mat D ℂ) :
    HasDerivAt (gateStep r L R V) (columnGenerator r L R V) 0 := by
  have he := (deriv_gas r (parallelGate L R)).fun_mul
    (deriv_parallel (fun _ : Coord n => V))
  simpa only [gateStep,columnGenerator,gas_zero,empty_gate,zero_smul,add_zero,tensor_one,
    one_mul,mul_one,single_gate] using! he

theorem gateStep_limit [Nonempty D] (r : Coord n → I → ℂ) (L R : I → Mat D ℂ) (V : Mat D ℂ) :
    Tendsto (fun k => gateStep r L R V (dt k) ^ k) atTop (𝓝 (exp (columnGenerator r L R V))) :=
  product_limit (gateStep_deriv r L R V) (gateStep_zero r L R V)

def gated (L R : I → Mat D ℂ) (V : Mat D ℂ) (t : ℝ) (a b : Option I) :=
  gate L R a b * (1 + t • V)

theorem layer_gateStep (r : Coord n → I → ℂ) (L R : I → Mat D ℂ) (V : Mat D ℂ)
    (t : ℝ) (p : Option I → ℂ) (q : Coord n → Option I → ℂ)
    (h : ∀ x i, p i * q x i = tickWeight r x i t) :
    layer (fun x a b => (p a * q x b) • gated L R V t a b) = gateStep r L R V t := by
  rw [layer_weight, gateStep,gas,Finset.sum_mul]
  refine sum_congr rfl fun a _ => ?_
  simp only [h,Matrix.smul_mul,parallelGate,tensor_mul,gated]

theorem time_gateStep (r : Coord n → I → ℂ) (L R : I → Mat D ℂ) (V : Mat D ℂ)
    (t : ℝ) (p : Option I → ℂ) (q : Coord n → Option I → ℂ)
    (h : ∀ x i, p i * q x i = tickWeight r x i t) (B : Coord n → Mat D ℂ) (k : ℕ) :
    (gateStep r L R V t ^ k * tensor B).trace =
      (cycleProd (fun x => Matrix.of fun s v : Fin k → Option I =>
        ((∏ i, p (s i)) * (∏ i, q x (v i))) * cutTransfer k (gated L R V t) (B x) s v)).trace := by
  rw [← layer_gateStep r L R V t p q h,time_space]
  apply congrArg Matrix.trace
  congr 1
  · exact Subsingleton.elim _ _
  funext x
  apply Matrix.ext
  intro s v
  exact transfer_weight (gated L R V t) (B x) p (q x) s v

end QXY
